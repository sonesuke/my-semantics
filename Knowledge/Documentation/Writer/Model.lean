import Knowledge.Documentation.Document.Model

/-! # 書き手のモデル

書き手は、伝えたいことを、種類に従って、節の並びにする。伝えたいことと従う種類は書き手の胸の内にあり、
文書に実際に現れるのは、どの種類の文書かと、節だけである。 -/

namespace Knowledge.Documentation

/-- 書き手。伝えたいことと、従う種類を持つ。 -/
structure Writer where
  content : Content  -- 伝えたいこと
  genre : Genre      -- 従う種類

/-- 種類に従って書く。文書が書き手の種類の文書として出され、種類に従い、
どの節が述べる事柄も、種類の方針どおり、その話題を置いてよい働きの節にある。 -/
def Writer.Follows (w : Writer) (d : Document) : Prop :=
  d.genre = w.genre ∧ d.Conforms ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → ∃ m, s.ReadAs d.genre m ∧ d.genre.place (w.content.topic p) m

/-- 意味を保つ。書き手の内容のどの事柄も、どこかの節の本文が述べ、内容にない事柄を述べる節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。読み手によらず、文章そのものについて決まる。 -/
def Writer.Faithful (w : Writer) (d : Document) : Prop :=
  (∀ p ∈ w.content.points, ∃ s ∈ d.sections, s.States p) ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → p ∈ w.content.points

end Knowledge.Documentation
