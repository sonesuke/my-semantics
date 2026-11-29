import Knowledge.Development.Artifact.Model

/-! # Issueのモデル -/

namespace Knowledge.Development

/-- Issue。親子に分かれることがあり、子の Issue は、親の要件の一部を引き受ける。
前提とする要件は、作った時点の成果物が取り込んでいなければならない要件。子どうしの順番は、Issue どうしに直接張らず、
ここから導く。 -/
structure Issue where
  changeRequest : Artifact.ChangeRequest  -- 変更要件
  prerequisites : List Requirement        -- 前提とする要件
  children : List Issue                   -- 子の Issue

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

/-! ## 親子 -/

/-- leaf の Issue。子を持たない。葉の要件を束ねたもので、作業の単位になり、PR はこれに応える。 -/
def Issue.Leaf (i : Issue) : Prop :=
  i.children = []

/-- 子が親の要件を覆う。親の要件一つずつは、どれも、いずれかの子の要件一つである。 -/
def Issue.Covered (i : Issue) : Prop :=
  ∀ p ∈ i.atoms, ∃ c ∈ i.children, p ∈ c.atoms

/-- 子が親の要件を覆っていれば、子の要件がすべて成り立つとき、親の要件もすべて成り立つ。 -/
theorem Issue.requirements_hold_of_children (i : Issue) (hc : i.Covered) {a : Artifact}
    (h : ∀ c ∈ i.children, ∀ r ∈ c.requirements, r.Holds a) : ∀ r ∈ i.requirements, r.Holds a := by
  apply i.requirements_hold_of_atoms
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hc p hp
  simp only [Issue.atoms, List.mem_flatten, List.mem_map] at hpc
  obtain ⟨_, ⟨r, hr, rfl⟩, hpr⟩ := hpc
  exact h c hc r hr p hpr

/-! ## 順番と状態

順番は Issue どうしの要件で決まる構造、済んだ・Blocked は今の成果物に対して決まる状態。 -/

/-- 先に済んでいなければならない。`b` が前提とする要件を、`a` が提案している。 -/
def Issue.Precedes (a b : Issue) : Prop :=
  ∃ r ∈ b.prerequisites, r ∈ a.requirements

/-- 済んだ。提案する要件が、どれも成果物に取り込まれている。 -/
def Issue.DoneAt (i : Issue) (a : Artifact) : Prop :=
  ∀ r ∈ i.requirements, r ∈ a.requirements

/-- Blocked。前提とする要件のどれかが、成果物にまだ取り込まれていない。Issue だけでは決まらず、成果物に対して決まる。 -/
def Issue.BlockedAt (i : Issue) (a : Artifact) : Prop :=
  ∃ r ∈ i.prerequisites, r ∉ a.requirements

/-- 先に済んでいなければならない Issue の要件が、どれもまだ取り込まれていなければ、Blocked。 -/
theorem Issue.blockedAt_of_precedes {i j : Issue} {a : Artifact} (h : i.Precedes j)
    (hn : ∀ r ∈ i.requirements, r ∉ a.requirements) : j.BlockedAt a := by
  obtain ⟨r, hrj, hri⟩ := h
  exact ⟨r, hrj, hn r hri⟩

/-- 仕掛り可能。済んでおらず、leaf で、Blocked でない。順番や並行して進められるかは、書かなくてもここから分かる。 -/
def Issue.StartableAt (i : Issue) (a : Artifact) : Prop :=
  ¬i.DoneAt a ∧ i.Leaf ∧ ¬i.BlockedAt a

/-! ## 良い親 Issue -/

/-- 進められる。済んでいない子があれば、その中に Blocked でない子がある。子の順番に循環がなければ、成り立つ。 -/
def Issue.ProgressingAt (i : Issue) (a : Artifact) : Prop :=
  (∃ c ∈ i.children, ¬c.DoneAt a) → ∃ c ∈ i.children, ¬c.DoneAt a ∧ ¬c.BlockedAt a

/-- 良い親 Issue。子が親の要件を覆い、今の成果物で進められる。子の順番は、子の前提とする要件から導ける（`Issue.Precedes`）。
子の PR のマージや Issue の書き換えで成果物や Issue が変わっても、保たれるべき条件である。 -/
def Issue.HealthyAt (i : Issue) (a : Artifact) : Prop :=
  i.Covered ∧ i.ProgressingAt a

/-- 良い親 Issue で、子がどれも leaf なら、済んでいない子があるかぎり、仕掛り可能な子がある。 -/
theorem Issue.HealthyAt.exists_startable {i : Issue} {a : Artifact} (h : i.HealthyAt a)
    (hl : ∀ c ∈ i.children, c.Leaf) (hu : ∃ c ∈ i.children, ¬c.DoneAt a) :
    ∃ c ∈ i.children, c.StartableAt a := by
  obtain ⟨c, hc, hd, hb⟩ := h.2 hu
  exact ⟨c, hc, hd, hl c hc, hb⟩

end Knowledge.Development
