import Knowledge.Documentation.Model
import Knowledge.Development.Behavior.Model
import Knowledge.Development.Constraint.Model

/-! # 要件のモデル

要件は、成果物が満たすべき条件。Issue で提案され、PR で取り込まれると成果物の要件になり、一部はリジェクトされる。
リポジトリは、取り込まれた要件の集積である。要件の形は、どの状態でも同じ。 -/

namespace Knowledge.Development

/-- 葉の命題。成果物について成り立つか成り立たないかが決まる。中身（何を言っているか）は扱わない。 -/
opaque Proposition : Type

/-- 形式的に検証できる。成り立つことを、論証で示せる。実装できる程度にはっきりしている命題が、これを満たす。
葉まで分けた要件の葉に求めるもので、一つひとつを実動作で検証できる必要はない。 -/
opaque Proposition.Formal : Proposition → Prop

/-- 命題を書いている語。要件が、どのコンテキストの言葉（使う人から見た言葉か、実装の言葉か）で書かれているかを見るのに使う。 -/
opaque Proposition.words : Proposition → List Documentation.Word

/-- 要件。葉の命題か、下の要件にいくつかに分けたもの。分けた要件は、下の要件がすべて成り立つときに成り立つ。
上の要件（「使いやすくする」など）は、下に分けていくと、どこかで葉の命題に行き着く。
要件が満たされたかは、振る舞いに置き換えずに、要件の言葉で書く。 -/
inductive Requirement where
  | atom (p : Proposition)          -- 葉の命題（要件一つ）
  | all (parts : List Requirement)  -- 下の要件に分けたもの（すべてのかつ）

/-- 要件の出どころ。要件は、振る舞いか制約から来る。振る舞いから来る要件は、その振る舞いの言葉で書く。 -/
inductive Requirement.Basis where
  | behavior (b : Behavior)      -- 振る舞い
  | constraint (c : Constraint)  -- 制約

/-- 葉の要件（要件一つ）の並び。 -/
def Requirement.atoms : Requirement → List Proposition
  | .atom p => [p]
  | .all parts => (parts.attach.map fun ⟨r, _⟩ => r.atoms).flatten

end Knowledge.Development
