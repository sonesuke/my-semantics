import Knowledge.Development.Behavior.Model

/-! # ユースケースのモデル

ユースケースは、使い方を表す。具体的な状態（水準の列）を受け取り、振る舞いを順に当てていく（畳み込む）。
y = f1 (f2 (f3 x)) の x が始まりの状態、f3・f2・f1 が振る舞いの列、y が期待値（終わりの状態）である。
振る舞いはシステムが何をするかを、ユースケースはそれをどう使うかを表す。主な流れの順番は、振る舞いの列として断面に残る。 -/

namespace Knowledge.Development

open Classical in
/-- 振る舞いの期待値を、因子 `fs` の状態に当てる。振る舞いの因子が `fs` なら、期待値（意図された新たな状態）を返す。
因子が合わない振る舞いは、状態を変えない（ユースケースは、因子の合う振る舞いだけを並べる。`UseCase.fits`）。 -/
noncomputable def Behavior.apply (b : Behavior) {fs : List Factor} (c : Factor.Case fs) : Factor.Case fs :=
  if h : b.factors = fs then h ▸ b.expected (h ▸ c) else c

/-- 因子が合えば、当てた結果は期待値である。 -/
theorem Behavior.apply_self (b : Behavior) (c : Factor.Case b.factors) : b.apply c = b.expected c := by
  simp [Behavior.apply]

/-- ユースケース。使い方を表す。始まりの状態に、振る舞いの列を順に当てていき、期待値（終わりの状態）に着く。
振る舞いと違い、因子を変数のまま扱わず、具体的な水準の列から始まる。列のどの振る舞いも、ユースケースと同じ因子の上の操作である。
使い方を表すので、使う者（主体）がいる。主体は、列の操作を当てる者で、ユースケースの起点として語られる（「john が」）。
主体は、因子の水準である必要はない。システムは、主体が誰かを、主体が操作に渡した水準を通してしか知らない。 -/
structure UseCase where
  subject : Level                                   -- 主体（列の操作を当てる者）
  factors : List Factor                             -- 因子
  start : Factor.Case factors                       -- 始まりの状態
  behaviors : List Behavior                         -- 振る舞いの列（当てる順）
  expected : Factor.Case factors                    -- 期待値（終わりの状態）
  fits : ∀ b ∈ behaviors, b.factors = factors       -- 列のどの振る舞いも、同じ因子の上の操作

/-- 期待される畳み込み。始まりの状態に、列の振る舞いの期待値を順に当てた状態。 -/
noncomputable def UseCase.planned (u : UseCase) : Factor.Case u.factors :=
  u.behaviors.foldl (fun s b => b.apply s) u.start

/-- 振る舞いと噛み合う。列の振る舞いの期待値を順に当てると、ユースケースの期待値に着く。
ユースケースの期待値と、振る舞いの期待値が食い違うと、仕様が二通りの終わりの状態を言うことになる。 -/
def UseCase.Coherent (u : UseCase) : Prop :=
  u.planned = u.expected

end Knowledge.Development
