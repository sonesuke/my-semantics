import Knowledge.Documentation.Writer.Model
import Knowledge.Documentation.Reader.Model

/-! # 情報伝達のモデル

書き手が内容を種類に従って節にし、役割を持つ読者がその節を読み取って頭の中にモデルを作る。
ここには、書き手・文書・読者の間に成り立つ性質を置く。 -/

namespace Knowledge.Documentation

/-! ## 書き手と文書 -/

/-- 種類に従って書く。文書が書き手の種類の文書として出され、種類に従い、
どの節が述べる事柄も、その話題（問い）に答える働きの節にある。 -/
def Writer.Follows (w : Writer) (d : Document) : Prop :=
  d.genre = w.genre ∧ d.Conforms ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → ∃ m, s.ReadAs d.genre m ∧ m.answers (w.content.topic p)

/-- 意味を保つ。書き手の内容のどの事柄も、どこかの節の本文が述べ、内容にない事柄を述べる節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。読み手によらず、文章そのものについて決まる。 -/
def Writer.Faithful (w : Writer) (d : Document) : Prop :=
  (∀ p ∈ w.content.points, ∃ s ∈ d.sections, s.States p) ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → p ∈ w.content.points

/-! ## 文書と読者 -/

/-- 知っている語で書かれている。どの節の語も、頭の中のモデル `K` が知っているか、文書の中で導入して定義した語である。
新しい概念なら、新しい語を導入して定義しないと、かえって理解を損ねる。 -/
def Document.Familiar (K : MentalModel) (d : Document) : Prop :=
  ∀ s ∈ d.sections, ∀ w ∈ s.style.diction.words,
    K.Knows w ∨ ∃ s' ∈ d.sections, w ∈ s'.style.diction.introduces

/-! ## 書き手と読者 -/

/-- 内容が役割に足りる。役割のどの目的についても、それが求める話題の事柄が内容にある。
足りなければ、どう並べてどう書いても、その目的は果たせない。 -/
def Role.Serves (r : Role) (c : Content) : Prop :=
  ∀ g ∈ r.purposes, ∀ t, g.Needs t → ∃ p ∈ c.points, c.topic p = t

/-- `K.Holds p` は「頭の中のモデル `K` が、事柄 `p` を持つ」。 -/
opaque MentalModel.Holds : MentalModel → Point → Prop

/-- 理解する。読み進め方として成り立つ過程があり、最後のモデルが書き手の内容のどの事柄も持つ。
書き手が伝えたことを、自分のモデルの語彙や信念に対応づけるか、新しく加えられたとき、理解したという。
意味を保つ（`Writer.Faithful`）と違い、読み手によって決まる。 -/
def Reader.Understands (R : Reader) (w : Writer) (e : Document) : Prop :=
  ∃ p, R.Valid e R.initial p ∧ ∀ q ∈ w.content.points, (Reader.last R.initial p).Holds q

/-- 優先する。同じ書き手の内容について、どちらも意味を保ち、読者 `R` にとって `d₁` の方が理解までの距離が小さい。 -/
def Reader.Prefers (R : Reader) (w : Writer) (d₁ d₂ : Document) : Prop :=
  w.Faithful d₁ ∧ w.Faithful d₂ ∧ R.DistanceLt d₁ d₂

end Knowledge.Documentation
