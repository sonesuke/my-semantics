import Knowledge.Documentation.Document.Content.Model
import Knowledge.Documentation.Document.Genre.Model

/-! # 文書のモデル

文書は、内容を、種類に従って、節の並びにしたもの。節は働きと事柄と文体を持ち、種類は働きの並びと、内容を節にする方針を決める。 -/

namespace Knowledge.Documentation

/-! ## 節 -/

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

/-! ## 文書 -/

/-- 文書。内容を、種類に従って、節の並びにしたもの。
そうなっているかは、意味を保つ（`Faithful`）と、従う（`Conforms`）で確かめる。 -/
structure Document where
  content : Content       -- 内容
  genre : Genre           -- 種類
  sections : List Section  -- 節の並び（実際に書いた節）

/-- 並びに従う。節の働きは種類の働きの並びの順に沿って並び、省いてはいけない働きの節をすべて含む。
並びにない働きの節は置けない。働きは名前で比べる。 -/
def Document.Ordered (d : Document) : Prop :=
  (d.sections.map (·.move.name)).Sublist (d.genre.moves.map (·.name)) ∧
    ∀ m ∈ d.genre.moves, m.optional = false → m.name ∈ d.sections.map (·.move.name)

/-- 従う。節が種類の働きの並びに従い、節をまたいだ文体がその種類の決まりを満たし、どの節も働きにふさわしい文体を取り、
どの事柄も、種類の方針どおり、その話題を置いてよい働きの節にある。
読者が種類の働きの並びを知っていれば、どこに何があるかを探す負担が減る。 -/
def Document.Conforms (d : Document) : Prop :=
  d.Ordered ∧ d.genre.style (d.sections.map (·.style)) ∧ (∀ s ∈ d.sections, s.Styled) ∧
    ∀ s ∈ d.sections, ∀ p ∈ s.points, d.genre.place (d.content.topic p) s.move

/-- 意味を保つ。内容のどの事柄も、どこかの節で伝わり、内容にない事柄を伝える節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。 -/
def Document.Faithful (d : Document) : Prop :=
  (∀ p ∈ d.content.points, ∃ s ∈ d.sections, p ∈ s.points ∧ s.Conveys p) ∧
    ∀ s ∈ d.sections, ∀ p ∈ s.points, p ∈ d.content.points

end Knowledge.Documentation
