import Knowledge.Documentation.Document.Content.Model
import Knowledge.Documentation.Document.Style.Model

/-! # 文書の種類のモデル -/

namespace Knowledge.Documentation

/-! ## 働き -/

/-- 働き。ある種類の文書の中で、節が読む人の目的（理解する、判断する）に対して果たす働き。結論を述べる、根拠を示す、
判断を求めるなど。何についての節かは、節の本文が伝える事柄から読み取る。働きは書き手の胸の内にあり、
節は持たない。読む人は見出しから、どの働きの節かを読み取る。働きは種類の構成要素で、種類ごとに定める。
同じ「判断を求める」でも、種類が違えば問うことも深さも違うため。働きが決まれば、それにふさわしい書き方も決まるので、
働きが文体を持つ。省いてよいかも、その種類がその働きをどう期待するかで決まるので、働きが持つ。
同じ種類の中では、働きどうしを名前で区別する。 -/
structure Move where
  name : String             -- 名前
  style : Style → Prop      -- この働きにふさわしい文体
  optional : Bool := false  -- 省いてよいか

/-! ## 種類 -/

/-- 文書の種類。提案書、PREP法、PRなど。読者が種類に対して持つ期待（何がどの順にあり、何は無いこともあるか）を表す。
働きの並びを持ち、並びの順番がそのまま節の順番になる。省いてよいかは働きが持つ。
節ごとの文体は働きが持つので、種類は節をまたいだ文体だけを持つ。 -/
structure Genre where
  moves : List Move             -- 働きの並び
  style : List Style → Prop     -- 節をまたいだ文体が満たすべき決まり
  place : Topic → Move → Prop   -- 内容を節にする方針：その話題の事柄を、その働きの節に置いてよい

/-- 話題と同じ名前の働きの節に置く方針。話題と働きが一対一に対応する種類で使う。 -/
def Genre.sameName (t : Topic) (m : Move) : Prop :=
  t.name = m.name

end Knowledge.Documentation
