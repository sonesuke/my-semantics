/-! # 振る舞いのモデル

振る舞いは操作で、状態を引数にとり、新たな状態を返す。状態は、因子ごとに水準を一つずつ並べたもの（水準の列）である。
振る舞いには、二つの側がある。期待される振る舞いは、引数の状態ごとに、返すことが意図された新たな状態（期待値）を持ち、仕様の側にある。
観測される振る舞いは、実装全体が決め、その操作を動かしたときに返る新たな状態として現れる（`Implementation.observe`。実装を持つ成果物の側に置く）。
二つを引数の状態ごとに照合して、同じなら、実装全体が振る舞いを実現している（`Behavior.RealizedBy`）。
返す新たな状態は、引数と同じ因子の状態なので、そのまま次の振る舞いの引数になる。

振る舞いは、いくつもの抽象度にまたがる。ユースケースの振る舞い（`Need.behavior`）は要求と同じ高さにあり、
もっと細かい振る舞いは実装に近い高さにある。 -/

namespace Knowledge.Development

/-- 水準の中身。因子がとりうる値。 -/
opaque Level.impl : NonemptyType

/-- 水準。因子がとる具体的な値（「ログイン済み」「未ログイン」など）。 -/
abbrev Level : Type := Level.impl.type

instance : Nonempty Level := Level.impl.property

/-- 因子。状態を形づくる変数で、とりうる水準を持つ。名前で区別する。 -/
structure Factor where
  name : String         -- 名前
  levels : List Level   -- とりうる水準

/-- 水準の並びが、因子の並びに合う。因子ごとに、その因子のとりうる水準が、同じ順に一つずつある。 -/
def Factor.Fits : List Factor → List Level → Prop
  | [], [] => True
  | f :: fs, l :: ls => l ∈ f.levels ∧ Factor.Fits fs ls
  | _, _ => False

/-- 組み合わせ（状態）。因子ごとに、その因子のとりうる水準を一つ選んで並べたもの（水準の列）。 -/
abbrev Factor.Case (fs : List Factor) : Type :=
  {ls : List Level // Factor.Fits fs ls}

/-- 組み合わせの一覧。因子ごとの水準を掛け合わせて、組み合わせ（状態）を並べる。検証が、引数の状態一つずつを確かめるのに使う。 -/
def Factor.cases : (fs : List Factor) → List (Factor.Case fs)
  | [] => [⟨[], trivial⟩]
  | f :: fs => f.levels.attach.flatMap fun l => (Factor.cases fs).map fun c => ⟨l.1 :: c.1, l.2, c.2⟩

/-- どの組み合わせも、組み合わせの一覧にある。一覧の組み合わせをすべて確かめれば、どの組み合わせも確かめたことになる。 -/
theorem Factor.mem_cases : ∀ (fs : List Factor) (c : Factor.Case fs), c ∈ Factor.cases fs
  | [], ⟨[], _⟩ => List.mem_singleton.mpr rfl
  | [], ⟨_ :: _, h⟩ => h.elim
  | _ :: _, ⟨[], h⟩ => h.elim
  | f :: fs, ⟨l :: ls, ⟨hl, hs⟩⟩ => by
      rw [Factor.cases, List.mem_flatMap]
      exact ⟨⟨l, hl⟩, List.mem_attach _ _, List.mem_map.mpr ⟨⟨ls, hs⟩, Factor.mem_cases fs ⟨ls, hs⟩, rfl⟩⟩

/-- 期待される振る舞い。成果物が何をするか。振る舞いは操作で、状態を引数にとり、新たな状態を返す。
期待値は、振る舞いが返すことが意図された新たな状態で、引数と同じ因子の状態である。結果を因子と別の型で持たないので、
返した状態を、そのまま次の振る舞いの引数にできる。どの状態にも期待値があるので、どの状態でも照合できる。
操作は名前で区別する（「送る」など）。同じ因子の上でも、操作が違えば別の振る舞いである。
一つの振る舞いは複数の実装の協調で実現されるので、実装全体を相手にする（`Implementation.observe`）。 -/
structure Behavior where
  name : String                                          -- 操作の名前
  factors : List Factor                                  -- 因子
  expected : Factor.Case factors → Factor.Case factors   -- 引数の状態ごとの期待値（意図された新たな状態）

/-- 振る舞いの抽象度。大きいほど抽象的。事実の抽象度（`Fact.level`）と同じ物差しで測る。 -/
opaque Behavior.level : Behavior → Nat

end Knowledge.Development
