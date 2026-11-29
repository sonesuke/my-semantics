/-! # 要件のモデル

要件は、成果物が満たすべき条件。Issue で提案され、PR で取り込まれると成果物の要件になり、一部はリジェクトされる。
リポジトリは、取り込まれた要件の集積である。要件の形は、どの状態でも同じ。 -/

namespace Knowledge.Development

/-- 葉の命題。成果物について成り立つか成り立たないかが決まる。実装できる程度にはっきりしていて、形式的に検証できる。
中身（何を言っているか）は扱わない。 -/
opaque Proposition : Type

/-- 要件。葉の命題を、論理結合子でつないだ論理式。要件が満たされたかは、振る舞いに置き換えずに、要件の言葉で書く。
上の要件（「使いやすくする」など）は、下に分けていくと、どこかで葉の命題に行き着く。 -/
inductive Requirement where
  | atom (p : Proposition)            -- 葉の命題（要件一つ）
  | and (r₁ r₂ : Requirement)         -- かつ
  | or (r₁ r₂ : Requirement)          -- または
  | not (r : Requirement)             -- でない

/-- 葉の要件（要件一つ）の並び。 -/
def Requirement.atoms : Requirement → List Proposition
  | .atom p => [p]
  | .and r₁ r₂ => r₁.atoms ++ r₂.atoms
  | .or r₁ r₂ => r₁.atoms ++ r₂.atoms
  | .not r => r.atoms

end Knowledge.Development
