/-! # 言葉遣い

節全体の語の選び方。読者が知らない語（`Document.unfamiliar`）の費用に関わるので、文の組み立てと分けて持つ。 -/

namespace Knowledge.Documentation

/-- 語 -/
opaque Word : Type

/-- 同じ概念を指す。`w.Synonym w'` は「語 `w` と `w'` が同じものを指す」。 -/
opaque Word.Synonym : Word → Word → Prop

opaque Diction.impl : NonemptyType

/-- 言葉遣い。節全体の語の選び方。本文から読み取るので、空でない型にしておく（中身は置かない）。 -/
abbrev Diction : Type := Diction.impl.type

instance : Nonempty Diction := Diction.impl.property

/-- 使っている語。言い直しを見つけるのと、読者が知らない語を見つけるのに使う。 -/
opaque Diction.words : Diction → List Word

/-- 新しく導入する語。その節で初めて持ち込み、意味を示す語。読者が知らなくても、導入して定義すれば使ってよい。 -/
opaque Diction.introduces : Diction → List Word

/-- 具体的な言葉遣い。例・数値・固有の事柄を選ぶ。 -/
opaque Diction.Concrete : Diction → Prop

/-- 番号で参照する。PR や Issue を `#123` のように番号で参照する言葉遣い。GitHub では番号が展開されて表示される。 -/
opaque Diction.References : Diction → Prop

/-- 新しい語を導入しない。それまでに出てきた言葉だけで書く。結論や判断を求める節で、
読者がいちばん大事なところで立ち止まらないようにする。語は背景や説明の節で導入しておく。 -/
def Diction.NoNewWords (d : Diction) : Prop :=
  d.introduces = []

/-- 言い直さない。使っている語のうち、同じ概念を指す語は同じ語である。
言い直しは節をまたいで起こるので、言葉遣いの並びについての条件にする。
同じものを別の言葉で書くと、読者は別のものかと迷い、実質的に新しい語を持ち込むことになる。 -/
def Diction.NoRephrasing (ds : List Diction) : Prop :=
  ∀ w ∈ ds.flatMap Diction.words, ∀ w' ∈ ds.flatMap Diction.words, w.Synonym w' → w = w'

end Knowledge.Documentation
