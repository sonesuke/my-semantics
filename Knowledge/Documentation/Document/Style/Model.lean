import Knowledge.Documentation.Document.Style.Format
import Knowledge.Documentation.Document.Style.Diction
import Knowledge.Documentation.Document.Style.Construction

/-! # 文体のモデル

文体は、節の本文がどう書かれているか。本文の形（箇条書き、表など）と、節全体の言葉遣い（どの語を選ぶか）と、
文の組み立ての並びからなる。どれも本文から読み取れる。
文体の性質は、それぞれ形・言葉遣い・文の組み立ての側に置き、文体はその三つを組にするだけにする。 -/

namespace Knowledge.Documentation

/-- 文体。本文の形と、節全体の言葉遣いと、文の組み立ての並び。言葉遣いの性質（具体的、新しい語を導入しない）は
節全体で見るので一つにし、組み立ては文ごとに違うので文の数だけ持つ。 -/
structure Style where
  format : Format                -- 形：本文がどんなまとまりで書かれているか
  diction : Diction              -- 言葉遣い：節全体の語の選び方
  constructions : Constructions  -- 組み立ての並び：文ごとの組み立て
deriving Nonempty

end Knowledge.Documentation
