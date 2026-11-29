import Knowledge.Documentation.Document.Content
import Knowledge.Documentation.Document.Move

/-! # 節 -/

namespace Knowledge.Documentation

/-- 節。働きと、伝える事柄と、文体を持つ。 -/
structure Section where
  move : Move          -- 働き
  points : List Point  -- 伝える事柄
  style : Style        -- 文体

/-- 働きにふさわしい文体を取っている -/
def Section.Styled (s : Section) : Prop :=
  s.move.style s.style

/-- `s.Conveys p` は「節 `s` が、その書き方で事柄 `p` を伝える」。言い換えで条件や留保が落ちれば伝わらない。
伝わるかは言葉遣いと文の組み立ての両方で決まるので、文体の部品ではなく節について置く。 -/
opaque Section.Conveys : Section → Point → Prop

end Knowledge.Documentation
