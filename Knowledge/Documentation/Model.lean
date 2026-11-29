import Knowledge.Documentation.Writer.Model
import Knowledge.Documentation.Reader.Model

/-! # 情報伝達のモデル

書き手が内容を種類に従って節にし、役割を持つ読者がその節を読み取って頭の中にモデルを作る。
満たさなければ文書を reject すべき受け入れの条件と、受け入れた文書どうしを比べるコストの2段からなる。 -/

namespace Knowledge.Documentation

/-! ## 理解する -/

/-- `K.Holds p` は「頭の中のモデル `K` が、事柄 `p` を持つ」。 -/
opaque MentalModel.Holds : MentalModel → Point → Prop

/-- 理解している。頭の中のモデル `K` が、書き手の内容のどの事柄も持つ。
書き手が伝えたことを、自分のモデルの語彙や信念に対応づけるか、新しく加えられたとき、理解したという。 -/
def MentalModel.Understands (K : MentalModel) (w : Writer) : Prop :=
  ∀ q ∈ w.content.points, K.Holds q

/-- 目的を果たせる。頭の中のモデル `K` が、役割の目的が必要とするどの話題についても、その話題に答える事柄を持つ。
役割が必要とする話題を、モデルが網羅している。 -/
def Role.Fulfilled (r : Role) (K : MentalModel) : Prop :=
  ∀ g ∈ r.purposes, ∀ t, g.Needs t → ∃ p, K.Holds p ∧ p.topic = t

/-! ## 受け入れの条件 -/

/-- 意味を保つ。書き手の内容のどの事柄も、どこかの節の本文が述べ、内容にない事柄を述べる節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。読み手によらず、文章そのものについて決まる。 -/
def Writer.Faithful (w : Writer) (d : Document) : Prop :=
  (∀ p ∈ w.content.points, ∃ s ∈ d.sections, s.States p) ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → p ∈ w.content.points

/-- 目的を果たせる。読者が文書を読み終えたモデルで、書き手の内容を理解し、その上で役割の目的を果たせることがある。
理解すると、モデルに書き手の内容の事柄が加わる。そのモデルが、役割が必要とする話題を網羅していればよい。
理解しないまま、もともと知っていたことや誤解で目的を果たしても、文書が伝えたことにはならない。 -/
def Reader.Fulfills (R : Reader) (w : Writer) (d : Document) : Prop :=
  ∃ K, R.reads d K ∧ K.Understands w ∧ R.role.Fulfilled K

/-- 受け入れられる。書き手の内容について意味を保ち、読者が読んで、内容を理解した上で目的を果たせる。満たさなければ reject する。 -/
def Document.Acceptable (w : Writer) (R : Reader) (d : Document) : Prop :=
  w.Faithful d ∧ R.Fulfills w d

/-! ## コスト

種類に従って書き、種類を期待して読むこと、読者が知っていそうな語で書き、語彙を広げながら読むことは、
情報伝達のコストを下げる。 -/

/-- 種類に従って書く。文書が書き手の種類の文書として出され、種類に従い、
どの節が述べる事柄も、その話題（問い）に答える働きの節にある。 -/
def Writer.Follows (w : Writer) (d : Document) : Prop :=
  d.genre = w.genre ∧ d.Conforms ∧
    ∀ s ∈ d.sections, ∀ p, s.States p → ∃ m, s.Indicates d.genre m ∧ m.answers p.topic

open Classical in
/-- 種類の費用。読者が知っている種類の文書が、種類に従っていなければかかる。 -/
noncomputable def Reader.genreCost (R : Reader) (d : Document) : Nat :=
  if R.expects d.genre ∧ ¬d.Conforms then R.surprise else 0

open Classical in
/-- 知らない語。文書の語のうち、モデル `K` が知らず、文書の中で導入もされていないもの。出てくるたびに数える。
新しい概念なら、新しい語を導入して定義すればよい。 -/
noncomputable def Document.unfamiliar (K : MentalModel) (d : Document) : List Word :=
  (d.sections.flatMap (·.style.diction.words)).filter fun w =>
    decide (¬K.Knows w ∧ ¬∃ s ∈ d.sections, w ∈ s.style.diction.introduces)

/-- 語彙の費用。読む前のモデルが知らず、導入もされていない語一つごとにかかる。 -/
noncomputable def Reader.vocabularyCost (R : Reader) (d : Document) : Nat :=
  R.lookup * (d.unfamiliar R.initial).length

/-- 読む費用。基本の費用に、種類の費用と語彙の費用を加えたもの。 -/
noncomputable def Reader.totalCost (R : Reader) (d : Document) : Nat :=
  R.baseCost d + R.genreCost d + R.vocabularyCost d

/-- 優先する。どちらも受け入れられ、読者 `R` にとって `d₁` の方が読む費用が小さい。 -/
def Reader.Prefers (R : Reader) (w : Writer) (d₁ d₂ : Document) : Prop :=
  d₁.Acceptable w R ∧ d₂.Acceptable w R ∧ R.totalCost d₁ < R.totalCost d₂

end Knowledge.Documentation
