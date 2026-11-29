import Knowledge.Documentation.Document.Style.Model

/-! # 働き -/

namespace Knowledge.Documentation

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

end Knowledge.Documentation
