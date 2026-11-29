import Knowledge.Documentation.Document.Content.Model
import Knowledge.Documentation.Document.Genre.Model

/-! # 文書のモデル

文書は、内容を、種類に従って、節の並びにしたもの。節は、実際に書かれた見出しと本文。
どの働きの節か、どう書かれているか、何を伝えるかは、節から読み取る。
種類は働きの並びと、内容を節にする方針を決める。 -/

namespace Knowledge.Documentation

/-! ## 節 -/

/-- 本文。節の見出しの下に実際に書かれたもの。地の文、箇条書き、表などのまとまりからなる。 -/
opaque Body : Type

/-- 節。実際の文書に書かれている、見出しと本文。働きは書き手の胸の内にあり、節は持たない。
読む人は見出しを見て、種類への期待と照らして、どの働きの節かを読み取る。 -/
structure Section where
  heading : String  -- 見出し
  body : Body       -- 本文

/-- 文体。本文から読み取れる、どう書かれているか。 -/
noncomputable opaque Section.style : Section → Style

/-- `s.Conveys p` は「節 `s` が、その本文で事柄 `p` を伝える」。言い換えで条件や留保が落ちれば伝わらない。
節が伝える事柄は、これだけで表す。書き手が書いたつもりの事柄は、書き手の胸の内にしかない。 -/
opaque Section.Conveys : Section → Point → Prop

/-- `s.ReadAs g m` は「種類 `g` のもとで、節 `s` は働き `m` の節として読める」。
見出しと同じ名前の働きが、種類の中にある。 -/
def Section.ReadAs (s : Section) (g : Genre) (m : Move) : Prop :=
  m ∈ g.moves ∧ m.name = s.heading

/-! ## 文書 -/

/-- 文書。内容を、種類に従って、節の並びにしたもの。
そうなっているかは、意味を保つ（`Faithful`）と、従う（`Conforms`）で確かめる。 -/
structure Document where
  content : Content       -- 内容
  genre : Genre           -- 種類
  sections : List Section  -- 節の並び（実際に書いた節）

/-- 並びに従う。節の見出しは種類の働きの名前の並びの順に沿って並び、省いてはいけない働きの見出しをすべて含む。
並びにない働きの見出しの節は置けない。 -/
def Document.Ordered (d : Document) : Prop :=
  (d.sections.map (·.heading)).Sublist (d.genre.moves.map (·.name)) ∧
    ∀ m ∈ d.genre.moves, m.optional = false → m.name ∈ d.sections.map (·.heading)

/-- 働きにふさわしい文体を取る。どの節も、見出しから読み取れる働きがあり、本文の文体がその働きにふさわしい。
どの働きの節かは種類がないと決まらないので、文書について置く。 -/
def Document.Styled (d : Document) : Prop :=
  ∀ s ∈ d.sections, ∃ m, s.ReadAs d.genre m ∧ m.style s.style

/-- 従う。節が種類の働きの並びに従い、節をまたいだ文体がその種類の決まりを満たし、どの節も働きにふさわしい文体を取り、
どの節が伝える事柄も、種類の方針どおり、その話題を置いてよい働きの節にある。
読者が種類の働きの並びを知っていれば、どこに何があるかを探す負担が減る。 -/
def Document.Conforms (d : Document) : Prop :=
  d.Ordered ∧ d.genre.style (d.sections.map (·.style)) ∧ d.Styled ∧
    ∀ s ∈ d.sections, ∀ p, s.Conveys p → ∃ m, s.ReadAs d.genre m ∧ d.genre.place (d.content.topic p) m

/-- 意味を保つ。内容のどの事柄も、どこかの節が伝え、内容にない事柄を伝える節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。 -/
def Document.Faithful (d : Document) : Prop :=
  (∀ p ∈ d.content.points, ∃ s ∈ d.sections, s.Conveys p) ∧
    ∀ s ∈ d.sections, ∀ p, s.Conveys p → p ∈ d.content.points

end Knowledge.Documentation
