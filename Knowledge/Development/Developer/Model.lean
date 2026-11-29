import Knowledge.Development.Artifact.Model
import Knowledge.Documentation.Reader.MentalModel.Model

/-! # 開発者のモデル

開発者は、これからコードを読む人。ルールと実装を読む費用は、読まれるたびにかかる。
承認者は、開発者たちに代わって、この費用が不当に増えないかを判断するゲートキーパーである（`PullRequest.approver`）。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 開発者。これからコードを読む人。読む前の頭の中のモデル（どのルールを知っているか）によって、実装の読みやすさが変わる。
費用の単位は何でもよいが、同じ基準で測る。 -/
structure Developer where
  rule : Rule → Nat                                    -- ルールを覚える費用
  learned : List Rule → MentalModel                    -- それらのルールを覚えた後の頭の中のモデル
  implementation : MentalModel → Implementation → Nat  -- その頭の中のモデルで、実装を読む費用

/-- ルールを覚える費用の合計。数で測らないのは、一つのルールにすべてを詰め込めるため。 -/
def Rule.cost (c : Developer) (rules : List Rule) : Nat :=
  (rules.map c.rule).sum

/-- 実装を読む費用の合計。それらのルールを覚えた開発者の頭の中のモデルで読む。 -/
def Implementation.cost (c : Developer) (rules : List Rule) (is : List Implementation) : Nat :=
  (is.map (c.implementation (c.learned rules))).sum

/-- ルールと実装の費用。ルールを増やすと前者が増え後者が減るので、和で釣り合いを測る。 -/
def Artifact.ruleImplementationCost (c : Developer) (a : Artifact) : Nat :=
  Rule.cost c a.rules + Implementation.cost c a.rules a.implementations

/-- 実装が最小。要求・振る舞い・ルールが同じものの中で、実装の費用が最小である。 -/
def Artifact.MinimalImplementation (c : Developer) (a : Artifact) : Prop :=
  a.Correct ∧ a.Conforms ∧
    ∀ b : Artifact, b.requirements = a.requirements → b.behaviors = a.behaviors →
      b.rules = a.rules → b.Correct → b.Conforms →
      Implementation.cost c a.rules a.implementations ≤ Implementation.cost c b.rules b.implementations

end Knowledge.Development
