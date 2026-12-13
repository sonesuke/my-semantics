import Knowledge.Development.Actor.Model
import Knowledge.Development.Behavior.Model
import Knowledge.Documentation.Model

/-! # ユースケースのモデル

ユースケースは、使い方を表す。言及した因子と水準で、始まりの状態と、振る舞いの名前と引数の列と、終わりの状態を書く。 -/

namespace Knowledge.Development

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

/-- ユースケースを言い表す語（主体と、一歩で指す振る舞いの名前の語）。要件を書く、使う人から見た言葉は、この語である（`Artifact.SpeaksUseCases`）。 -/
opaque UseCase.words : UseCase → List Documentation.Word

end Knowledge.Development
