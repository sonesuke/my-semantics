import Knowledge.Documentation.Writer.Content.Model
import Knowledge.Documentation.Document.Genre.Model

/-! # 文書のモデル

文書は、書き手が内容を種類に従って節の並びにしたもの。文書に実際にあるのは、どの種類の文書として出されたかと、
節（見出しと本文）だけ。どの働きの節か、どう書かれているか、何を述べているかは、節から読み取る。
内容は書き手の胸の内にある（`Writer`）。 -/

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

/-- `s.States p` は「節 `s` の本文が、事柄 `p` を述べている」。言い換えで条件や留保が落ちれば述べていない。
読み手によらず、文章そのものについて決まる。読み手に伝わるかは、読み手の頭の中で決まる。
節が述べる事柄は、これだけで表す。書き手が書いたつもりの事柄は、書き手の胸の内にしかない。 -/
opaque Section.States : Section → Point → Prop

/-- `s.ReadAs g m` は「種類 `g` のもとで、節 `s` は働き `m` の節として読める」。
見出しと同じ名前の働きが、種類の中にある。 -/
def Section.ReadAs (s : Section) (g : Genre) (m : Move) : Prop :=
  m ∈ g.moves ∧ m.name = s.heading

/-! ## 文書 -/

/-- 文書。どの種類の文書として出されたかと、実際に書かれた節の並び。
どの種類の文書かは見れば分かり、読み手はそれを手がかりに種類への期待を当てはめる。 -/
structure Document where
  genre : Genre            -- どの種類の文書として出されたか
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

/-- 従う。節が種類の働きの並びに従い、節をまたいだ文体がその種類の決まりを満たし、どの節も働きにふさわしい文体を取る。
どれも文書と種類だけで決まり、読み手も見て分かる。事柄を方針どおりの節に置いたかは、
事柄の話題を内容が決めるので、書き手の側で確かめる（`Writer.Follows`）。
読者が種類の働きの並びを知っていれば、どこに何があるかを探す負担が減る。 -/
def Document.Conforms (d : Document) : Prop :=
  d.Ordered ∧ d.genre.style (d.sections.map (·.style)) ∧ d.Styled

end Knowledge.Documentation
