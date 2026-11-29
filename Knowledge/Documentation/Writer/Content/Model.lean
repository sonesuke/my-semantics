import Knowledge.Documentation.Reader.Role.Model

/-! # 内容のモデル

内容は、何を伝えるか。どう並べるか（働きの並び）やどう書くか（文体）とは独立に決まる。 -/

namespace Knowledge.Documentation

/-- 事柄。結論、理由、条件、具体例など、伝えたい一つのこと。 -/
opaque Point : Type

/-- 内容。伝えたい事柄と、それぞれが何についての話か。 -/
structure Content where
  points : List Point     -- 伝えたい事柄
  topic : Point → Topic   -- 事柄ごとの話題：その事柄が、読む人のどの問いに答えるか

end Knowledge.Documentation
