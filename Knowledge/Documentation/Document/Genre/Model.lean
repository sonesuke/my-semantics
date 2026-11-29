import Knowledge.Documentation.Writer.Content.Model
import Knowledge.Documentation.Document.Style.Model

/-! # 文書の種類のモデル -/

namespace Knowledge.Documentation

/-! ## 働き -/

/-- 働き。ある種類の文書の中で、節が読む人に対して果たすこと。結論を述べる、根拠を示す、判断を求めるなど。
働きそのものは、読む人のどの問いに（`answers`）、どういう書き方で（`style`）答えるか。
働きは種類ごとに定める。同じ「判断を求める」でも、種類が違えば問うことも深さも違うため。
書き手の胸の内にあり、節は持たない。同じ種類の中では、名前で区別する。 -/
structure Move where
  name : String             -- 名前
  answers : Topic → Prop    -- 期待される働き：どの問いに答える節か
  style : Style → Prop      -- どういう書き方で答えるか
  optional : Bool := false  -- 省いてよいか（種類がこの働きをどう期待するかで決まる）

/-! ## 種類 -/

/-- 文書の種類。提案書、PREP法、PRなど。読者が種類に対して持つ期待（何がどの順にあり、何は無いこともあるか）を表す。
節ごとの文体は働きが持つので、種類は節をまたいだ文体だけを持つ。 -/
structure Genre where
  moves : List Move             -- 働きの並び。並びの順番がそのまま節の順番になる
  style : List Style → Prop     -- 節をまたいだ文体が満たすべき決まり

end Knowledge.Documentation
