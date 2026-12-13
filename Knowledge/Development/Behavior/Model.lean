/-! # 振る舞いのモデル

因子と水準から状態と引数を作り、期待される振る舞い（`Behavior`）を定める。 -/

namespace Knowledge.Development

/-- 水準。因子がとる値（「ログイン済み」「未ログイン」など）。値の幅を一つの水準にしてよい（応答時間の「3 秒以内」「3 秒より長い」）。 -/
opaque Level : Type

/-- 因子。状態や引数を形づくる変数で、とりうる水準を持つ（ID 欄、入れる ID）。名前で区別する。 -/
structure Factor where
  name : String         -- 名前
  levels : List Level   -- とりうる水準

/-- 水準の並びが、因子の並びに合う。因子と水準が同じ数だけあり、どの水準も、同じ位置の因子がとりうる水準である。 -/
def Factor.Fits : List Factor → List Level → Prop
  | [], [] => True
  | f :: fs, l :: ls => l ∈ f.levels ∧ Factor.Fits fs ls
  | _, _ => False

/-- 状態。どの因子が、どの水準をとっているか（ID 欄 = john、ログイン中の人 = なし）。引数も同じ形で表す（入れる ID = john）。 -/
abbrev Factor.Case (fs : List Factor) : Type :=
  {ls : List Level // Factor.Fits fs ls}

/-- ガード。状態と引数の組で、操作ができるか（ログイン画面が出ていなければ「送る」はできない）。 -/
abbrev Behavior.Guard (fs ps : List Factor) : Type :=
  Factor.Case fs → Factor.Case ps → Prop

/-- ガードを満たす組。操作ができる状態と引数の組。 -/
abbrev Behavior.Guard.Case {fs ps : List Factor} (g : Behavior.Guard fs ps) : Type :=
  {x : Factor.Case fs × Factor.Case ps // g x.1 x.2}

/-- 期待値。ガードを満たす組（`Behavior.Guard.Case`）から、操作のあとの状態への写像。ガードを満たさない組には、期待値はない。
操作の前と同じ因子の状態なので、そのまま次の振る舞いの状態にできる。 -/
abbrev Behavior.Expected (fs ps : List Factor) (g : Behavior.Guard fs ps) : Type :=
  g.Case → Factor.Case fs

/-- 期待される振る舞い。成果物が何をするか。振る舞いは操作で、状態と引数をとり、ガードを満たせば、操作のあとの状態（期待値）を返す。
引数は、操作のたびに外から渡され、状態に残らない値（入れる ID など）。操作は名前で区別する。 -/
structure Behavior where
  name : String                                 -- 操作の名前
  factors : List Factor                         -- 因子（状態）
  params : List Factor                          -- 引数の因子（操作が受け取る値）
  guard : Behavior.Guard factors params         -- ガード
  expected : Behavior.Expected factors params guard  -- 期待値

/-! ## 外から見える振る舞い

外から見える振る舞いは、変えて本番に出ると、利用者の操作やデータが残るので、戻せない。取り返しのつかなさの源である。 -/

/-- 外から見える。振る舞いが、成果物の外の利用者から観測できる（ログイン画面の「送る」）。どの振る舞いが外から見えるかは、人が判定する。 -/
opaque Behavior.Exposed : Behavior → Prop

end Knowledge.Development
