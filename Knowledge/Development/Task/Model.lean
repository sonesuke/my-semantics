import Knowledge.Development.Task.ChangeRequest
import Knowledge.Development.Verification.Model

/-! # Task のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- 作業の種類。仕様（`Artifact.Spec`）を変えるかで分ける。変更は変更要件を持ち、リファクタリングはなぜだけを持つ。 -/
inductive Task.Kind where
  | change (changeRequest : Task.ChangeRequest)
  | refactoring (justification : Justification)

/-- Task。一つの PR が受け持つ作業の単位。種類と、先に取り込まれているべき要件（前提）と、触れてよい作業領域を持つ。 -/
structure Task where
  kind : Task.Kind                        -- 作業の種類
  prerequisites : List Requirement        -- 先に取り込まれているべき要件
  workArea : InformationArchitecture.Map.Zone -- 触れてよい作業領域
  formReason : Option Justification := none -- 既定の形から外れてよい理由
  refactoringReason : Option Justification := none -- エントロピーがある作業領域で、先にリファクタリングを置かない理由

/-- 成果物に当てる変更要件。リファクタリングでは、仕様をそのままにする。 -/
def Task.changeRequest (t : Task) : Task.ChangeRequest :=
  match t.kind with
  | .change cr => cr
  | .refactoring j => Task.ChangeRequest.keep j

/-- 読む費用を下げる Task である。 -/
def Task.Refactoring (t : Task) : Prop :=
  ∃ j, t.kind = .refactoring j

/-- リファクタリングで成果物に当てる変更要件は、何も変えない変更要件である。 -/
theorem Task.changeRequest_of_refactoring {t : Task} (h : t.Refactoring) :
    ∃ j, t.changeRequest = Task.ChangeRequest.keep j := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by simp [Task.changeRequest, hj]⟩

/-- この Task が提案する要件。 -/
def Task.requirements (t : Task) : List Requirement :=
  t.changeRequest.proposed

/-- 一通りの実動作確認で、要件一つずつがどれも確かめられる。 -/
def Task.Bundled (t : Task) : Prop :=
  ∃ es : List Evidence, ∀ p ∈ t.changeRequest.atoms, Evidence.Exercises es p

/-- `b` の前提のうち、`a` が提案するものがある。 -/
def Task.Precedes (a b : Task) : Prop :=
  ∃ r ∈ b.prerequisites, r ∈ a.requirements

/-- 前提とする要件が、まだ成果物に取り込まれていない。 -/
def Task.BlockedAt (t : Task) (a : Artifact) : Prop :=
  ∃ r ∈ t.prerequisites, r ∉ a.spec.requirements

/-- Task が済んだ。提案する要件がすべて取り込まれ、リファクタリングなら、その作業が取り込まれた（`refactoringMerged`）。 -/
def Task.DoneAt (t : Task) (a : Artifact) (refactoringMerged : Prop) : Prop :=
  (∀ r ∈ t.requirements, r ∈ a.spec.requirements) ∧ (t.Refactoring → refactoringMerged)

/-- 提案する要件が空でも、対応する作業が取り込まれるまでリファクタリングは済んでいない。 -/
theorem Task.doneAt_iff_of_refactoring {t : Task} {a : Artifact} {merged : Prop}
    (h : t.Refactoring) : t.DoneAt a merged ↔ merged := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact ⟨fun hd => hd.2 h, fun hm => ⟨by simp [Task.requirements, hj, Task.ChangeRequest.keep], fun _ => hm⟩⟩

/-! ## 作業の既定の形 -/

/-- 使う人から見た言葉で書かれた要件を、一通りの実動作確認で確かめられる単位に束ねる。 -/
def Task.GoodForm (t : Task) (upper : DomainModeling.Context) : Prop :=
  t.changeRequest.RequestWorded upper ∧ t.Bundled

/-! ## 外の巻き込み

外から見える振る舞いの変化は、戻せない。作業一つについて、その変化を、作業を始める時点の断面から見込む。 -/

open Classical in
/-- 外から見える振る舞いの変化（見込み）。変更要件を断面 `a` の仕様に当てたときの振る舞いの変化（`Behavior.changes`）のうち、
外から見えるもの（`Behavior.Change.Exposed`）。 -/
noncomputable def Task.exposedChanges (t : Task) (a : Artifact) : List Behavior.Change :=
  (Behavior.changes a.spec.behaviors (t.changeRequest.applySpec a.spec).behaviors).filter fun x => decide x.Exposed

/-- 外の巻き込み（見込み）。作業が加える・除く・変える、外から見える振る舞いの数。 -/
noncomputable def Task.outerReach (t : Task) (a : Artifact) : Nat :=
  (t.exposedChanges a).length

/-- リファクタリングは、外から見える振る舞いを変えない。仕様を変えないため。 -/
theorem Task.exposedChanges_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.exposedChanges a = [] := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  simp [Task.exposedChanges, hj, Task.ChangeRequest.applySpec_keep, Artifact.spec, Behavior.changes_self]

/-- リファクタリングは、外を巻き込まない。 -/
theorem Task.outerReach_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.outerReach a = 0 := by
  simp [Task.outerReach, Task.exposedChanges_of_refactoring h a]

end Knowledge.Development
