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

/-- 要件の中身。葉の命題か、下にいくつかに分けたもの。分けたものは、下がすべて成り立つときに成り立つ。
上の要件（「使いやすくする」など）は、下に分けていくと、どこかで葉の命題に行き着く。 -/
inductive Requirement.Body where
  | atom (p : Proposition)               -- 葉の命題（要件一つ）
  | all (parts : List Requirement.Body)  -- 下に分けたもの（すべてのかつ）

/-- 葉の命題の並び。 -/
def Requirement.Body.atoms : Requirement.Body → List Proposition
  | .atom p => [p]
  | .all parts => (parts.attach.map fun ⟨r, _⟩ => r.atoms).flatten

/-- 要件の出どころ。要件は、振る舞いか制約から来る。振る舞いから来る要件は、その振る舞いの言葉で書く。 -/
inductive Requirement.Basis where
  | behavior (b : Behavior)      -- 振る舞い
  | constraint (c : Constraint)  -- 制約

/-- 要件。取り込みの単位で、中身と、出どころ（振る舞いか制約）を持つ。 -/
structure Requirement where
  body : Requirement.Body            -- 中身
  basis : List Requirement.Basis     -- 出どころ

/-- 葉の要件（要件一つ）の並び。 -/
def Requirement.atoms (r : Requirement) : List Proposition :=
  r.body.atoms

/-- 出どころが、振る舞いの並び `bs` か制約の並び `cs` にある。 -/
def Requirement.Basis.Within (bs : List Behavior) (cs : List Constraint) : Requirement.Basis → Prop
  | .behavior b => b ∈ bs
  | .constraint c => c ∈ cs

/-- 要件には出どころがあり、そのすべてが断面にある。一部が消えたとき、残りだけからの論証で済ませない。 -/
def Requirement.Grounded (r : Requirement) (bs : List Behavior) (cs : List Constraint) : Prop :=
  r.basis ≠ [] ∧ ∀ b ∈ r.basis, b.Within bs cs

/-- 検算。出どころの振る舞いと制約が両方あれば根を持つ。 -/
example (p : Requirement.Body) (b : Behavior) (c : Constraint) :
    (Requirement.mk p [.behavior b, .constraint c]).Grounded [b] [c] := by
  simp [Requirement.Grounded, Requirement.Basis.Within]

/-- 検算。振る舞いが残っていても、もう一つの出どころの制約が消えた要件は根を持たない。 -/
example (p : Requirement.Body) (b : Behavior) (c : Constraint) :
    ¬(Requirement.mk p [.behavior b, .constraint c]).Grounded [b] [] :=
  fun h => List.not_mem_nil (h.2 (.constraint c) (by simp))

/-- 検算。出どころをすべて消しても根を持たない。 -/
example (p : Requirement.Body) (bs : List Behavior) (cs : List Constraint) :
    ¬(Requirement.mk p []).Grounded bs cs :=
  fun h => h.1 rfl

end Knowledge.Development
