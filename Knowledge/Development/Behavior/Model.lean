/-! # 振る舞いのモデル

振る舞いには、二つの側がある。期待される振る舞いは、因子・水準・期待値で書き、仕様の側にある。
観測される振る舞いは、実装全体が決め、動かしたときに結果として現れる（`Implementation.observe`。実装を持つ成果物の側に置く）。
二つを組み合わせごとに照合して、同じなら、実装全体が振る舞いを実現している（`Behavior.RealizedBy`）。

振る舞いは、いくつもの抽象度にまたがる。ユースケースの振る舞い（`Need.behavior`）は要求と同じ高さにあり、
もっと細かい振る舞いは実装に近い高さにある。 -/

namespace Knowledge.Development

/-- 水準の中身。因子がとりうる値。 -/
opaque Level.impl : NonemptyType

/-- 水準。因子がとりうる値（「ログイン済み」「未ログイン」など）。 -/
abbrev Level : Type := Level.impl.type

instance : Nonempty Level := Level.impl.property

/-- 結果の中身。期待値と、観測された結果がとる値。 -/
opaque Outcome.impl : NonemptyType

/-- 結果。期待値と、観測された結果がとる値。同じ型なので、照合できる。 -/
abbrev Outcome : Type := Outcome.impl.type

instance : Nonempty Outcome := Outcome.impl.property

/-- 因子。結果を左右する条件で、とりうる水準を持つ。名前で区別する。 -/
structure Factor where
  name : String         -- 名前
  levels : List Level   -- とりうる水準

/-- 組み合わせ。因子ごとに、その因子のとりうる水準を一つ選んだもの。 -/
def Factor.Case (fs : List Factor) : Type :=
  ∀ f ∈ fs, {l : Level // l ∈ f.levels}

/-- 期待される振る舞い。成果物が何をするか。因子と、水準の組み合わせごとの期待値を持つ。
どの組み合わせにも期待値があるので、どの組み合わせでも照合できる。
一つの振る舞いは複数の実装の協調で実現されるので、実装全体を相手にする（`Implementation.observe`）。 -/
structure Behavior where
  factors : List Factor                       -- 因子
  expected : Factor.Case factors → Outcome    -- 組み合わせごとの期待値


/-- 振る舞いの抽象度。大きいほど抽象的。事実の抽象度（`Fact.level`）と同じ物差しで測る。 -/
opaque Behavior.level : Behavior → Nat

end Knowledge.Development
