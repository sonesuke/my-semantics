import Knowledge.Development.Actor.Model
import Knowledge.Documentation.Model

/-! # ユースケースのモデル

ユースケースは、使い方を表す。言及した因子と水準で、始まりの状態と、振る舞いの名前と引数の列と、終わりの状態を書く。
状態を形づくる因子と水準は、ユースケースから洗い出す。 -/

namespace Knowledge.Development

/-! ## 状態 -/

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

/-! ## ユースケース -/

/-- ユースケースの一歩。操作する者と、当てる振る舞いの名前と、言及した引数。操作する者は、一歩ごとに違ってよい（alice が止め、bob が送る）。 -/
structure UseCase.Step where
  actor : Actor.Value         -- 操作する者（アクターの値）
  name : String               -- 振る舞いの名前
  params : List Factor        -- 言及した引数の因子（言及した水準だけを持つ）
  arg : Factor.Case params    -- 言及した引数

/-- ユースケース。主体（「john が」）が、始まりの状態から、振る舞いを名前で指して引数を渡し、順に当てて、期待値（終わりの状態）に着く。 -/
structure UseCase where
  name : String                   -- 名前（何を確かめる使い方か）
  subject : Actor.Value           -- 主体（列の操作を当てる者。アクターの値）
  factors : List Factor           -- 言及した因子（言及した水準だけを持つ）
  start : Factor.Case factors     -- 始まりの状態
  steps : List UseCase.Step       -- 列（当てる順に、振る舞いの名前と言及した引数）
  expected : Factor.Case factors  -- 期待値（終わりの状態）

/-- ユースケースを言い表す語（主体と、一歩で指す振る舞いの名前の語）。要件を書く、使う人から見た言葉は、この語である（`Artifact.Spec.SpeaksUseCases`）。 -/
opaque UseCase.words : UseCase → List Documentation.Word

/-- ユースケースが語るアクター。主体と、一歩を操作する者の種類。 -/
def UseCase.actors (u : UseCase) : List Actor :=
  u.subject.actor :: u.steps.map (·.actor.actor)

/-- 主体の種類は、ユースケースが語るアクターにある。 -/
theorem UseCase.subject_mem_actors (u : UseCase) : u.subject.actor ∈ u.actors :=
  List.mem_cons_self

end Knowledge.Development
