/-! # 形

本文のまとまりの形。箇条書き、表、地の文など。見出しと同じく、見れば分かる。 -/

namespace Knowledge.Documentation

/-- `Format` の中身。中身は置かず、空でない型であることだけを持つ。 -/
opaque Format.impl : NonemptyType

/-- 形。本文がどんなまとまりで書かれているか。箇条書き、表、地の文など。
本文から読み取るので、空でない型にしておく（中身は置かない）。 -/
abbrev Format : Type := Format.impl.type

/-- `Format` は空でない。 -/
instance : Nonempty Format := Format.impl.property

/-- 箇条書きである。並列する項目を一つずつ立てて示す。 -/
opaque Format.Bulleted : Format → Prop

/-- 表である。項目ごとに同じ観点の値を並べて示す。 -/
opaque Format.Tabular : Format → Prop

/-- 表のセルが短い。セルには短い言葉だけを書き、補足は表の外に出す。セルの中に長く書くと、表が読みにくくなる。 -/
opaque Format.ShortCells : Format → Prop

end Knowledge.Documentation
