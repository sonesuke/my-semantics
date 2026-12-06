/-! # 言葉遣い

節全体の語の選び方。読者が知らない語（`Document.unfamiliar`）の費用に関わるので、文の組み立てと分けて持つ。 -/

namespace Knowledge.Documentation

/-- 語 -/
opaque Word : Type

/-- 同じ概念を指す。`w.Synonym w'` は「語 `w` と `w'` が同じものを指す」。 -/
opaque Word.Synonym : Word → Word → Prop

/-- 揃っている。範囲 `ws` の語のうち、同じものを指す語は同じ語である。
範囲を引数に取るので、文書の中（`Diction.NoRephrasing`）でも、それより広い範囲でも、同じ中身を使える。
揃えることの段は範囲で違ってよいので、段はここでは決めず、使う側が決める。 -/
def Word.Aligned (ws : List Word) : Prop :=
  ∀ w ∈ ws, ∀ w' ∈ ws, w.Synonym w' → w = w'

/-- `Diction` の中身。中身は置かず、空でない型であることだけを持つ。 -/
opaque Diction.impl : NonemptyType

/-- 言葉遣い。節全体の語の選び方。本文から読み取るので、空でない型にしておく（中身は置かない）。 -/
abbrev Diction : Type := Diction.impl.type

/-- `Diction` は空でない。 -/
instance : Nonempty Diction := Diction.impl.property

/-- 使っている語。言い直しを見つけるのと、読者が知らない語を見つけるのに使う。 -/
opaque Diction.words : Diction → List Word

/-- 新しく導入する語。その節で初めて持ち込み、意味を示す語。読者が知らなくても、導入して定義すれば使ってよい。 -/
opaque Diction.introduces : Diction → List Word

/-- 具体的な言葉遣い。例・数値・固有の事柄を選ぶ。 -/
opaque Diction.Concrete : Diction → Prop

/-- 新しい語を導入しない。それまでに出てきた言葉だけで書く。結論や判断を求める節で、
読者がいちばん大事なところで立ち止まらないようにする。語は背景や説明の節で導入しておく。 -/
def Diction.NoNewWords (d : Diction) : Prop :=
  d.introduces = []

/-- 言い直さない。言葉遣いの並びで使っている語を範囲として、揃っている（`Word.Aligned`）。
言い直しは節をまたいで起こるので、言葉遣いの並びについての条件にする。文書の中では、同義語を禁じるスタイルとして持つ。
同じものを別の言葉で書くと、読者は別のものかと迷い、実質的に新しい語を持ち込むことになる。 -/
def Diction.NoRephrasing (ds : List Diction) : Prop :=
  Word.Aligned (ds.flatMap Diction.words)

end Knowledge.Documentation
