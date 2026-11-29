import Knowledge.Development.Artifact.Model

/-! # Issueのモデル -/

namespace Knowledge.Development

/-- Issue -/
structure Issue where
  changeRequest : Artifact.ChangeRequest  -- 変更要件

/-- Issue が提案する要件。変更要件の提案する要件。PR で取り込まれるまでは、提案された状態にある。 -/
def Issue.requirements (i : Issue) : List Requirement :=
  i.changeRequest.proposed

/-- Issue の要件一つずつ。提案する要件の葉の命題の並び。PR の範囲の表の行は、これになる。 -/
def Issue.atoms (i : Issue) : List Proposition :=
  (i.requirements.map Requirement.atoms).flatten

/-- 詰め終わった。どの葉の命題も、形式的に検証できる。良い Issue は、要件をここまで分けて並べる。
詰め終わった Issue なら、要件が一つずつ判断でき、PR を承認できる。 -/
def Issue.Refined (i : Issue) : Prop :=
  ∀ p ∈ i.atoms, p.Formal

/-- 葉の命題がすべて成り立てば、Issue が提案する要件はすべて成り立つ。要件はすべてのかつで分けたものなので、
要件が満たされたかは、葉の命題一つずつで判断できる。 -/
theorem Issue.requirements_hold_of_atoms (i : Issue) {a : Artifact} (h : ∀ p ∈ i.atoms, p.Holds a) :
    ∀ r ∈ i.requirements, r.Holds a := by
  intro r hr p hp
  exact h p (List.mem_flatten.mpr ⟨r.atoms, List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩)

end Knowledge.Development
