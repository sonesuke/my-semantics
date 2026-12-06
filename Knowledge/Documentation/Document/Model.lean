import Knowledge.Documentation.Content.Model
import Knowledge.Documentation.Document.Genre.Model
import Knowledge.InformationArchitecture.Model

/-! # 文書のモデル

文書に実際にあるのは、どの種類の文書かと、節（見出しと本文と下の節）だけ。
どの働きの節か、どう書かれているか、何を述べているかは、節から読み取る。 -/

namespace Knowledge.Documentation

open Knowledge.InformationArchitecture (Block)

/-! ## 節 -/

/-- 本文。見出しの下に実際に書かれたもの。地の文、箇条書き、表などからなる。 -/
opaque Body : Type

/-- 節。見出しが文字列で、中身が本文のブロック（`Block`）。実際に書かれた見出しと本文と、下の節の並びを持つ。
どの働きの節かは、見出しから読み取る（`Section.Indicates`）。種類と、事柄を述べることは、ブロックの木の側でなく、文書の側に置く。 -/
abbrev Section : Type := Block String Body

/-- 見出しで使っている語。本文で使っている語（`Diction.words`）と同じく、見出しの文字列から読み取る。 -/
opaque Section.headingWords : Section → List Word

/-- 文体。本文がどう書かれているか。 -/
noncomputable opaque Section.style : Section → Style

/-- `s.States p` は「節 `s` が、本文か下の節で、事柄 `p` を述べている」。言い換えで条件や留保が落ちれば述べていない。
読み手によらず、文章そのものについて決まる（読み手が理解するかは `MentalModel.Understands`）。 -/
opaque Section.States : Section → Point → Prop

/-- `s.Indicates g m` は「節 `s` の見出しが、種類 `g` の働き `m` を示す」。見出しと同じ名前の働きが種類の中にある。
働きは書き手の胸の内にあり、読む人は見出しを手がかりに、どの働きの節かを知る。 -/
def Section.Indicates (s : Section) (g : Genre) (m : Move) : Prop :=
  m ∈ g.moves ∧ m.name = s.heading

/-! ## 文書 -/

/-- 文書。どの種類の文書として出されたかと、節の並び。どの種類の文書かは、見れば分かる。 -/
structure Document where
  genre : Genre            -- どの種類の文書として出されたか
  sections : List Section  -- 節の並び

/-- 並びに従う。節の見出しが種類の働きの並びの順を守り、省いてはいけない働きの見出しをすべて含む。 -/
def Document.Ordered (d : Document) : Prop :=
  (d.sections.map (·.heading)).Sublist (d.genre.moves.map (·.name)) ∧
    ∀ m ∈ d.genre.moves, m.optional = false → m.name ∈ d.sections.map (·.heading)

/-- 働きにふさわしい文体を取る。どの節も、見出しが示す働きがあり、その働きにふさわしい文体を取る。 -/
def Document.Styled (d : Document) : Prop :=
  ∀ s ∈ d.sections, ∃ m, s.Indicates d.genre m ∧ m.style s.style

/-- 事柄を、その問いに答える働きの節に置く。どの節が述べる事柄も、見出しが示す働きが、その事柄の話題に答える。 -/
def Document.Placed (d : Document) : Prop :=
  ∀ s ∈ d.sections, ∀ p, s.States p → ∃ m, s.Indicates d.genre m ∧ m.answers p.topic

/-- 従う。並びに従い、節をまたいだ文体が種類の決まりを満たし、働きにふさわしい文体を取り、
事柄をその問いに答える働きの節に置く。どれも文書と種類だけで決まる。 -/
def Document.Conforms (d : Document) : Prop :=
  d.Ordered ∧ d.genre.style (d.sections.map (·.style)) ∧ d.Styled ∧ d.Placed

end Knowledge.Documentation
