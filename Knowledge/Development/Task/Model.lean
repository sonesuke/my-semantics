import Knowledge.Development.Task.ChangeRequest
import Knowledge.Development.Verification.Model

/-! # Task のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- 作業の種類。仕様（`Artifact.Spec`）を変えるかで分ける。変更は、なぜと変更要件を持つ `Artifact.ChangeRequest` で表す。
リファクタリングは、仕様を変えずに読む費用を下げる作業なので、変更要件を持たず、なぜだけを持つ。 -/
inductive Task.Kind where
  | change (changeRequest : Artifact.ChangeRequest)
  | refactoring (justification : Justification)

/-- Task。一つの PR が受け持つ作業の単位。何をなぜ変えるかは変更要件が定め、Task はその作業に要る前提と、
触れてよい作業領域を持つ。前提は成果物に取り込まれているべき要件であり、作業どうしの順番はそこから導く。 -/
structure Task where
  kind : Task.Kind                        -- 作業の目的
  prerequisites : List Requirement        -- 先に取り込まれているべき要件
  workArea : InformationArchitecture.Map.Zone -- 触れてよい作業領域
  formReason : Option Justification := none -- 既定の形から外れてよい理由
  refactoringReason : Option Justification := none -- エントロピーがある作業領域で、先にリファクタリングを置かない理由

/-- Task の計画。子を持つ節では、子の成果をまとめて取り込む仕事を根の Task が表す。
子を並べた順に着手する必要はなく、着手の順番は前提要件と、待つリファクタリングから決まる。
リファクタリングは要件を提案しないので、要件の前提だけでは「先にリファクタリングして、それから変更」を表せない。
そこで、待つリファクタリングの計画を別に持つ。 -/
structure Task.Plan where
  task : Task               -- この節の作業
  children : List Task.Plan -- 子の作業の計画
  waitsFor : List Task.Plan := [] -- 先に済んでいるべきリファクタリングの計画

/-- 成果物に当てる変更要件。リファクタリングでは、仕様をそのままにする。 -/
def Task.changeRequest (t : Task) : Artifact.ChangeRequest :=
  match t.kind with
  | .change cr => cr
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
  ∃ r ∈ t.prerequisites, r ∉ a.spec.requirements

/-- Task が済んだ。変更の Task は、提案する要件がすべて取り込まれた時点で済む。
リファクタリングには提案する要件がないので、成果物の要件だけを見ても済んだかどうかは分からない。
呼び出す側が、対応する作業を取り込んだ記録を渡す。 -/
def Task.DoneAt (t : Task) (a : Artifact) (refactoringMerged : Prop) : Prop :=
  (∀ r ∈ t.requirements, r ∈ a.spec.requirements) ∧ (t.Refactoring → refactoringMerged)

/-- 提案する要件が空でも、対応する作業が取り込まれるまでリファクタリングは済んでいない。 -/
theorem Task.doneAt_iff_of_refactoring {t : Task} {a : Artifact} {merged : Prop}
    (h : t.Refactoring) : t.DoneAt a merged ↔ merged := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact ⟨fun hd => hd.2 h, fun hm => ⟨by simp [Task.requirements, hj, Artifact.ChangeRequest.keep], fun _ => hm⟩⟩

/-! ## 作業の既定の形 -/

/-- 使う人から見た言葉で書かれた要件を、一通りの実動作確認で確かめられる単位に束ねる。 -/
def Task.GoodForm (t : Task) (upper : DomainModeling.Context) : Prop :=
  t.changeRequest.RequestWorded upper ∧ t.Bundled

/-- 変更の Task が既定の形から外れるなら、理由が要る（逸脱の段）。
リファクタリングは提案する要件を持たないので、この形を問わない。 -/
def Task.FormJustified (t : Task) (upper : DomainModeling.Context) : Prop :=
  t.Refactoring ∨ Admits (t.GoodForm upper) (t.formReason = some ·)

/-- 既定の形を満たす作業には、形から外れる理由が要らない。 -/
theorem Task.formJustified_of_goodForm {upper : DomainModeling.Context} {t : Task}
    (h : t.GoodForm upper) : t.FormJustified upper :=
  .inr (.inl h)

/-! ## 構造化された計画 -/

/-- 計画の根の Task が提案する要件。 -/
def Task.Plan.requirements (p : Task.Plan) : List Requirement := p.task.requirements

/-- 計画の根の Task が提案する要件の葉。 -/
def Task.Plan.atoms (p : Task.Plan) : List Proposition := p.task.changeRequest.atoms

/-- 葉の命題がすべて成り立てば、Task が提案する要件はすべて成り立つ。要件はすべてのかつで分けたものなので、
要件が満たされたかは、葉の命題一つずつで判断できる。 -/
theorem Task.Plan.requirements_hold_of_atoms (i : Task.Plan) {a : Artifact} (h : ∀ p ∈ i.atoms, p.Holds a) :
    ∀ r ∈ i.requirements, r.Holds a := by
  intro r hr p hp
  exact h p (List.mem_flatten.mpr ⟨r.atoms, List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩)

/-! ## 親子 -/

/-- 末端の計画。子を持たない。葉の要件を束ねたもので、作業の単位になり、PR はこれに応える。 -/
def Task.Plan.Leaf (i : Task.Plan) : Prop :=
  i.children = []

/-- 子が親の要件を覆う。親の要件一つずつは、どれも、いずれかの子の要件一つである。 -/
def Task.Plan.Covered (i : Task.Plan) : Prop :=
  ∀ p ∈ i.atoms, ∃ c ∈ i.children, p ∈ c.atoms

/-- 子が親の要件を覆っていれば、子の要件がすべて成り立つとき、親の要件もすべて成り立つ。 -/
theorem Task.Plan.requirements_hold_of_children (i : Task.Plan) (hc : i.Covered) {a : Artifact}
    (h : ∀ c ∈ i.children, ∀ r ∈ c.requirements, r.Holds a) : ∀ r ∈ i.requirements, r.Holds a := by
  apply i.requirements_hold_of_atoms
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hc p hp
  simp only [Task.Plan.atoms, Artifact.ChangeRequest.atoms, List.mem_flatten, List.mem_map] at hpc
  obtain ⟨_, ⟨r, hr, rfl⟩, hpr⟩ := hpc
  exact h c hc r hr p hpr

/-! ## 順番と状態

順番は Task どうしの要件で決まる構造、済んだ・Blocked は今の成果物に対して決まる状態。 -/

/-- 先に済んでいなければならない。`b` が前提とする要件を `a` が提案しているか、`a` は `b` が待つリファクタリングである。 -/
def Task.Plan.Precedes (a b : Task.Plan) : Prop :=
  a.task.Precedes b.task ∨ (a.task.Refactoring ∧ a ∈ b.waitsFor)

/-- 計画の根の Task が済んだ。リファクタリングを済みとする記録は、計画ごとに渡す。 -/
def Task.Plan.DoneAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  i.task.DoneAt a (refactoringMerged i)

/-- Blocked。前提とする要件のどれかが成果物にまだ取り込まれていないか、待つリファクタリングのどれかがまだ取り込まれていない。 -/
def Task.Plan.BlockedAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  i.task.BlockedAt a ∨ ∃ w ∈ i.waitsFor, w.task.Refactoring ∧ ¬refactoringMerged w

/-- 前提とする要件を提案する Task の要件が、どれもまだ取り込まれていなければ、Blocked。 -/
theorem Task.Plan.blockedAt_of_precedes {i j : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (h : i.task.Precedes j.task) (hn : ∀ r ∈ i.requirements, r ∉ a.spec.requirements) : j.BlockedAt a merged := by
  obtain ⟨r, hrj, hri⟩ := h
  exact .inl ⟨r, hrj, hn r hri⟩

/-- 待つリファクタリングがまだ取り込まれていなければ、Blocked。 -/
theorem Task.Plan.blockedAt_of_waitsFor {i j : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (hr : i.task.Refactoring) (hw : i ∈ j.waitsFor) (hn : ¬merged i) : j.BlockedAt a merged :=
  .inr ⟨i, hw, hr, hn⟩

/-- 仕掛り可能。済んでおらず、leaf で、詰め終わっていて、Blocked でない。順番や並行して進められるかは、書かなくてもここから分かる。
リファクタリングの末端の計画 も、取り込まれるまでは作業の候補になる。 -/
def Task.Plan.StartableAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  ¬i.DoneAt a refactoringMerged ∧ i.Leaf ∧ i.task.changeRequest.Refined ∧ ¬i.BlockedAt a refactoringMerged

/-! ## 健全な計画 -/

/-- 進められる。済んでいない子があれば、その中に Blocked でない子がある。子の順番に循環がなく、前提が閉じていれば、成り立つ（`Task.Plan.progressingAt_of_acyclic`）。 -/
def Task.Plan.ProgressingAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  (∃ c ∈ i.children, ¬c.DoneAt a refactoringMerged) →
    ∃ c ∈ i.children, ¬c.DoneAt a refactoringMerged ∧ ¬c.BlockedAt a refactoringMerged

/-- 子の順番に循環がない。子どうしの「先に済んでいなければならない」をたどっても、同じ子に戻らない。
子は有限なので、どの子から順番をさかのぼっても、いつか前のない子に行き着く（整礎）。 -/
def Task.Plan.Acyclic (i : Task.Plan) : Prop :=
  WellFounded fun a b => a ∈ i.children ∧ b ∈ i.children ∧ a.Precedes b

/-- 待ちを足しても、循環は生まれない。整礎な順番 `R` に、`v` の後に来ないもの（`S`）から `v` への待ちを足した順番は、整礎である。
写し `h` で引き戻した形で述べる。足したあとの順番 `R'` の前後は、`h` で写すと、元の前後か、足した待ちになる。
`v` の後に来るものが `v` を待つと、`v` → … → `x` → `v` と戻るので、足す待ちの元を `v` の後に来ないものに限る。 -/
theorem Task.Plan.wellFounded_of_waits_added {α : Type} {R R' : α → α → Prop} (hR : WellFounded R) (h : α → α)
    {v : α} {S : α → Prop} (hS : ∀ x, S x → x ≠ v ∧ ¬Relation.TransGen R v x)
    (hR' : ∀ a b, R' a b → R (h a) (h b) ∨ (h b = v ∧ S (h a))) : WellFounded R' := by
  let R₁ : α → α → Prop := fun a b => R a b ∨ (b = v ∧ S a)
  -- `v` の後に来ないものは、足したあとの順番でも、さかのぼると止まる
  have hfree : ∀ y, ¬(y = v ∨ Relation.TransGen R v y) → Acc R₁ y := by
    intro y
    induction y using hR.induction with
    | _ y ih =>
      intro hy
      refine ⟨_, fun a hab => ?_⟩
      rcases hab with hab | ⟨rfl, _⟩
      · refine ih a hab fun hv => hy ?_
        rcases hv with rfl | hv
        · exact .inr (.single hab)
        · exact .inr (.tail hv hab)
      · exact absurd (.inl rfl) hy
  have h₁ : WellFounded R₁ := ⟨fun x => by
    induction x using hR.induction with
    | _ x ih =>
      refine ⟨_, fun a hab => ?_⟩
      rcases hab with hab | ⟨_, hs⟩
      · exact ih a hab
      · obtain ⟨hne, hn⟩ := hS a hs
        exact hfree a fun hv => hv.elim hne hn⟩
  exact Subrelation.wf (fun {a b} hab => hR' a b hab) (InvImage.wf h h₁)

/-- 前提が閉じている。どの子の前提とする要件も、成果物に取り込まれているか、子のどれかが提案している。
どの子が待つリファクタリングも、取り込まれているか、子のどれかである。計画の外の Task を待つ子がいない。 -/
def Task.Plan.PrerequisitesClosed (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  (∀ c ∈ i.children, ∀ r ∈ c.task.prerequisites, r ∈ a.spec.requirements ∨ ∃ c' ∈ i.children, r ∈ c'.requirements) ∧
    ∀ c ∈ i.children, ∀ w ∈ c.waitsFor, w.task.Refactoring → refactoringMerged w ∨ w ∈ i.children

/-- 子の順番に循環がなく、前提が閉じていれば、進められる。Blocked な子は、まだ済んでいない前の子を持つので、
順番をさかのぼると、循環がないかぎり、Blocked でない子に行き着く。 -/
theorem Task.Plan.progressingAt_of_acyclic {i : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (hw : i.Acyclic) (hp : i.PrerequisitesClosed a merged) : i.ProgressingAt a merged := by
  rintro ⟨c, hc, hnd⟩
  induction c using hw.induction with
  | _ c ih =>
    by_cases hb : c.BlockedAt a merged
    · rcases hb with ⟨r, hr, hra⟩ | ⟨w, hwc, hwr, hwm⟩
      · rcases hp.1 c hc r hr with hin | ⟨c', hc', hrc'⟩
        · exact absurd hin hra
        · exact ih c' ⟨hc', hc, .inl ⟨r, hr, hrc'⟩⟩ hc' fun hd => hra (hd.1 r hrc')
      · rcases hp.2 c hc w hwc hwr with hm | hwi
        · exact absurd hm hwm
        · exact ih w ⟨hwi, hc, .inr ⟨hwr, hwc⟩⟩ hwi fun hd => hwm ((Task.doneAt_iff_of_refactoring hwr).mp hd)
    · exact ⟨c, hc, hnd, hb⟩

/-- 健全な計画。子が親の要件を覆い、今の成果物で進められる。子の順番は、子の前提とする要件から導ける（`Task.Plan.Precedes`）。
子の PR のマージや計画の書き換えで成果物や計画が変わっても、保たれるべき条件である。 -/
def Task.Plan.HealthyAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  i.Covered ∧ i.ProgressingAt a refactoringMerged

/-- 健全な計画で、子がどれも詰め終わった leaf なら、済んでいない子があるかぎり、仕掛り可能な子がある。 -/
theorem Task.Plan.HealthyAt.exists_startable {i : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (h : i.HealthyAt a merged)
    (hl : ∀ c ∈ i.children, c.Leaf) (hr : ∀ c ∈ i.children, c.task.changeRequest.Refined)
    (hu : ∃ c ∈ i.children, ¬c.DoneAt a merged) : ∃ c ∈ i.children, c.StartableAt a merged := by
  obtain ⟨c, hc, hd, hb⟩ := h.2 hu
  exact ⟨c, hc, hd, hl c hc, hr c hc, hb⟩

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
  simp [Task.exposedChanges, hj, Artifact.ChangeRequest.applySpec_keep, Artifact.spec, Behavior.changes_self]

/-- リファクタリングは、外を巻き込まない。 -/
theorem Task.outerReach_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.outerReach a = 0 := by
  simp [Task.outerReach, Task.exposedChanges_of_refactoring h a]

end Knowledge.Development
