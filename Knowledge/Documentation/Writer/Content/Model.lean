import Knowledge.Documentation.Reader.Role.Model

/-! # 内容のモデル

内容は、何を伝えるか。どう並べるか（働きの並び）やどう書くか（文体）とは独立に決まる。 -/

namespace Knowledge.Documentation

/-- 事柄。結論、理由、条件、具体例など、伝えたい一つのこと。 -/
opaque Point : Type

/-- 事柄の話題。その事柄が、読む人のどの問いに答えるか。事柄そのものの性質で、誰が持っていても変わらない。 -/
opaque Point.topic : Point → Topic

/-- 内容。伝えたい事柄。 -/
structure Content where
  points : List Point  -- 伝えたい事柄

end Knowledge.Documentation
