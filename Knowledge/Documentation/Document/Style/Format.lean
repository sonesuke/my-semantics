/-! # 形

本文のまとまりの形。箇条書き、表、地の文など。見出しと同じく、見れば分かる。 -/

namespace Knowledge.Documentation

opaque Format.impl : NonemptyType

/-- 形。本文がどんなまとまりで書かれているか。箇条書き、表、地の文など。
本文から読み取るので、空でない型にしておく（中身は置かない）。 -/
abbrev Format : Type := Format.impl.type

instance : Nonempty Format := Format.impl.property

/-- 箇条書きである。並列する項目を一つずつ立てて示す。 -/
opaque Format.Bulleted : Format → Prop

/-- 表である。項目ごとに同じ観点の値を並べて示す。 -/
opaque Format.Tabular : Format → Prop

/-- 表のセルが短い。セルには短い言葉だけを書き、補足は表の外に出す。セルの中に長く書くと、表が読みにくくなる。 -/
opaque Format.ShortCells : Format → Prop

/-- 項目ごとの表である。項目ごとに表を一つ置き、その項目の値を行に並べる。項目ごとに行の数が違うものを一つの表にまとめない。 -/
opaque Format.TablePerItem : Format → Prop

/-- 項目ごとの小見出しである。項目ごとに、名前を小見出しに置き、その下に項目の中身を書く。 -/
opaque Format.SectionPerItem : Format → Prop

end Knowledge.Documentation
