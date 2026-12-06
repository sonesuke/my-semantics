import Knowledge.Development.Artifact.Model
import Knowledge.Development.Verification.Model

/-! # Task のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

/-- 作業の目的。要求は、なぜと変更要件を持つ `Artifact.ChangeRequest` で表す。
リファクタリングは、読む費用を下げる作業なので、変更要件を持たず、なぜだけを持つ。 -/
inductive Task.Kind where
  | request (changeRequest : Artifact.ChangeRequest)
  | refactoring (justification : Justification)

/-- Task。一つの PR が受け持つ作業の単位。何をなぜ求めるかは要求が定め、Task はその作業に要る前提と、
触れてよい区域を持つ。前提は成果物に取り込まれているべき要件であり、作業どうしの順番はそこから導く。 -/
structure Task where
  kind : Task.Kind                        -- 作業の目的
  prerequisites : List Requirement        -- 先に取り込まれているべき要件
  zone : InformationArchitecture.Map.Zone -- 触れてよい区域

/-- Task の計画。子を持つ節では、子の成果をまとめて取り込む仕事を根の Task が表す。
子を並べた順に着手する必要はなく、着手の順番は前提要件から決まる。 -/
structure Task.Plan where
  task : Task               -- この節の作業
  children : List Task.Plan -- 子の作業の計画

/-- 成果物に当てる変更要件。リファクタリングでは、要件・振る舞い・設計ルールをそのままにする。 -/
def Task.changeRequest (t : Task) : Artifact.ChangeRequest :=
  match t.kind with
  | .request cr => cr
  | .refactoring j => Artifact.ChangeRequest.keep j

/-- 読む費用を下げる Task である。 -/
def Task.Refactoring (t : Task) : Prop :=
  ∃ j, t.kind = .refactoring j

/-- リファクタリングで成果物に当てる変更要件は、何も変えない変更要件である。 -/
theorem Task.changeRequest_of_refactoring {t : Task} (h : t.Refactoring) :
    ∃ j, t.changeRequest = Artifact.ChangeRequest.keep j := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, by simp [Task.changeRequest, hj]⟩

/-- この Task が提案する要件。 -/
def Task.requirements (t : Task) : List Requirement :=
  t.changeRequest.proposed

/-- 一通りの実動作確認で、要件一つずつがどれも確かめられる。
一緒に確かめられる単位で束ねると、PR を作る人には一度に作れ、承認する人には検証の表が短い。 -/
def Task.Bundled (t : Task) : Prop :=
  ∃ es : List Evidence, ∀ p ∈ t.changeRequest.atoms, Evidence.Exercises es p

/-- `b` の前提のうち、`a` が提案するものがある。 -/
def Task.Precedes (a b : Task) : Prop :=
  ∃ r ∈ b.prerequisites, r ∈ a.requirements

/-- 前提とする要件が、まだ成果物に取り込まれていない。 -/
def Task.BlockedAt (t : Task) (a : Artifact) : Prop :=
  ∃ r ∈ t.prerequisites, r ∉ a.requirements

/-- Task が済んだ。要求の Task は、提案する要件がすべて取り込まれた時点で済む。
リファクタリングには提案する要件がないので、成果物の要件だけを見ても済んだかどうかは分からない。
呼び出す側が、対応する作業を取り込んだ記録を渡す。 -/
def Task.DoneAt (t : Task) (a : Artifact) (refactoringMerged : Prop) : Prop :=
  (∀ r ∈ t.requirements, r ∈ a.requirements) ∧ (t.Refactoring → refactoringMerged)

/-- 提案する要件が空でも、対応する作業が取り込まれるまでリファクタリングは済んでいない。 -/
theorem Task.doneAt_iff_of_refactoring {t : Task} {a : Artifact} {merged : Prop}
    (h : t.Refactoring) : t.DoneAt a merged ↔ merged := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact ⟨fun hd => hd.2 h, fun hm => ⟨by simp [Task.requirements, hj, Artifact.ChangeRequest.keep], fun _ => hm⟩⟩

end Knowledge.Development
