import Knowledge.Development.Task.Plan

/-! # Issue のモデル -/

namespace Knowledge.Development

/-- Issue は Task の計画を伝える文書。親子の分け方、作業の前提、既定の形から外れる理由は、
表している計画に属し、Issue はそこから読み取る。文書の形と伝わり方は Genre と Writer で扱う。 -/
structure Issue where
  taskPlan : Task.Plan -- この文書が表す計画

/-- この Issue が伝える作業。 -/
def Issue.task (i : Issue) : Task := i.taskPlan.task

/-- 各子 Issue は、子の計画を表す。 -/
def Issue.children (i : Issue) : List Issue := i.taskPlan.children.map Issue.mk

/-- 子 Issue が表す計画を集めると、元の計画の子になる。 -/
theorem Issue.taskPlan_children (i : Issue) :
    i.taskPlan.children = i.children.map Issue.taskPlan := by
  simp [Issue.children, List.map_map, Function.comp_def]

/-- Issue が表す Task の前提。 -/
def Issue.prerequisites (i : Issue) : List Requirement := i.task.prerequisites

/-- Issue が表す計画が待つリファクタリングの Issue。GitHub では、前提とする要件を提案する Issue と並んで、blocked by の相手になる。 -/
def Issue.waitsFor (i : Issue) : List Issue := i.taskPlan.waitsFor.map Issue.mk

/-- 前提がある。前提とする要件か、待つリファクタリングがある。 -/
def Issue.HasPrerequisites (i : Issue) : Prop :=
  i.prerequisites ≠ [] ∨ i.waitsFor ≠ []

/-- Issue が表す Task で触れてよい作業領域。 -/
def Issue.workArea (i : Issue) : InformationArchitecture.Map.Zone := i.task.workArea

/-- Issue が表す Task の変更要件。 -/
def Issue.changeRequest (i : Issue) : Task.ChangeRequest := i.task.changeRequest

/-- リファクタリングの Task を伝える Issue である。 -/
def Issue.Refactoring (i : Issue) : Prop := i.task.Refactoring

/-- リファクタリングの Issue の変更要件は、何も変えない変更要件である。 -/
theorem Issue.changeRequest_of_refactoring {i : Issue} (h : i.Refactoring) :
    ∃ j, i.changeRequest = Task.ChangeRequest.keep j :=
  i.task.changeRequest_of_refactoring h

/-- リファクタリングの Issue は、何も提案しない。 -/
theorem Issue.proposed_of_refactoring {i : Issue} (h : i.Refactoring) : i.changeRequest.proposed = [] := by
  obtain ⟨j, hj⟩ := Issue.changeRequest_of_refactoring h
  rw [hj]; rfl

/-- Issue が提案する要件。変更要件の提案する要件。PR で取り込まれるまでは、提案された状態にある。 -/
def Issue.requirements (i : Issue) : List Requirement :=
  i.task.requirements

/-- Issue の要件一つずつ。提案する要件の葉の命題の並び。PR の範囲の表の行は、これになる。 -/
def Issue.atoms (i : Issue) : List Proposition :=
  i.changeRequest.atoms

/-- Issue が表す Task の変更要件は詰め終わっている。 -/
def Issue.Refined (i : Issue) : Prop :=
  i.changeRequest.Refined

/-- leaf の Issue は、子のない計画を表す。 -/
def Issue.Leaf (i : Issue) : Prop := i.taskPlan.Leaf

/-- Issue が表す計画では、子 Task が親の要件を覆う。 -/
def Issue.Covered (i : Issue) : Prop := i.taskPlan.Covered

/-- 子 Issue が伝える要件がすべて成り立てば、覆われている親の要件も成り立つ。 -/
theorem Issue.requirements_hold_of_children (i : Issue) (hc : i.Covered) {a : Artifact}
    (h : ∀ c ∈ i.children, ∀ r ∈ c.requirements, r.Holds a) : ∀ r ∈ i.requirements, r.Holds a := by
  apply i.taskPlan.requirements_hold_of_children hc
  intro c hc r hr
  exact h ⟨c⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩) r hr

/-- Issue が表す Task が済んだ。取り込みは Issue、品質保証の実施は作業と断面に対応づけて引く。 -/
def Issue.DoneAt (i : Issue) (a : Artifact) (refactoringMerged : Issue → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.taskPlan.DoneAt a (fun p => refactoringMerged ⟨p⟩) recorded

/-- Issue が表す Task は前提が足りず、取りかかれない。 -/
def Issue.BlockedAt (i : Issue) (a : Artifact) (refactoringMerged : Issue → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.taskPlan.BlockedAt a (fun p => refactoringMerged ⟨p⟩) recorded

/-- Issue が表す計画は、今の成果物で仕掛り可能である。 -/
def Issue.StartableAt (i : Issue) (a : Artifact) (refactoringMerged : Issue → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.taskPlan.StartableAt a (fun p => refactoringMerged ⟨p⟩) recorded

/-- Issue が表す計画は、今の成果物で健全である。 -/
def Issue.HealthyAt (i : Issue) (a : Artifact) (refactoringMerged : Issue → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.taskPlan.HealthyAt a (fun p => refactoringMerged ⟨p⟩) recorded

end Knowledge.Development
