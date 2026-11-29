import Knowledge.Development.Justification.Model

/-! # 成果物のモデル -/

namespace Knowledge.Development

/-- 実装 -/
opaque Implementation : Type

/-- 振る舞い。成果物が何をするか。一つの振る舞いは複数の実装の協調で実現されるので、実装全体を相手にする。 -/
structure Behavior where
  RealizedBy : List Implementation → Prop  -- 実装全体が振る舞いを実現する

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

/-- 設計ルール。実装が従う決まり。要件でも振る舞いでもない。
ルールは各実装の書き方についての決まりなので、振る舞いと違い実装一つずつを相手にする。 -/
structure Rule where
  ConformedBy : Implementation → Prop  -- 実装一つがルールに適合する

/-- 成果物。開発者が作り、保守するもの。設計ルールも含める。 -/
structure Artifact where
  requirements : List Requirement        -- 要件
  behaviors : List Behavior              -- 振る舞い
  implementations : List Implementation  -- 実装
  rules : List Rule                      -- 設計ルール

/-- `p.Holds a` は「葉の命題 `p` が、成果物 `a` で成り立つ」。成果物が要件を持つので、成果物の後に置く。 -/
opaque Proposition.Holds : Proposition → Artifact → Prop

/-- 要件が成り立つ。論理式を、成果物で評価する。上の要件が成り立つかは、葉の真偽から論理で決まる。 -/
def Requirement.Holds : Requirement → Artifact → Prop
  | .atom p, a => p.Holds a
  | .and r₁ r₂, a => r₁.Holds a ∧ r₂.Holds a
  | .or r₁ r₂, a => r₁.Holds a ∨ r₂.Holds a
  | .not r, a => ¬r.Holds a

/-- 正しい。どの要件も成果物で成り立ち、どの振る舞いも実装全体が実現する。 -/
def Artifact.Correct (a : Artifact) : Prop :=
  (∀ r ∈ a.requirements, r.Holds a) ∧
    ∀ b ∈ a.behaviors, b.RealizedBy a.implementations

/-- 適合する。どの実装も、すべての設計ルールに適合する。 -/
def Artifact.Conforms (a : Artifact) : Prop :=
  ∀ r ∈ a.rules, ∀ i ∈ a.implementations, r.ConformedBy i

/-- 差分。操作ではなく前後の組にするのは、どの成果物に対する差分かを自分で示すため。 -/
structure Artifact.Diff where
  before : Artifact  -- 変更前
  after : Artifact   -- 変更後

/-- 変更要件。要件・振る舞い・設計ルールをどう変えるか。実装の変更は持たない。
変更前の状態を持たず変え方として持つのは、どの時点の成果物にも当てられるようにするため。
理由は差の正当化ではなく、要求の価値を述べる。 -/
structure Artifact.ChangeRequest where
  requirements : List Requirement → List Requirement  -- 要件の変え方
  behaviors : List Behavior → List Behavior           -- 振る舞いの変え方
  rules : List Rule → List Rule                       -- 設計ルールの変え方
  justification : Justification                       -- なぜこの変更を求めるか

/-- 変更要件を当てた成果物。適用先 `a` に変更要件 `cr` を当て、実装を `is` にしたもの。 -/
def Artifact.ChangeRequest.apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (is : List Implementation) : Artifact :=
  { requirements := cr.requirements a.requirements
    behaviors := cr.behaviors a.behaviors
    implementations := is
    rules := cr.rules a.rules }

end Knowledge.Development
