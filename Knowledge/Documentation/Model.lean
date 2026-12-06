import Knowledge.Documentation.Writer.Model
import Knowledge.Documentation.Reader.Model

/-! # 情報伝達のモデル

書き手が内容を種類に従って節にし、役割を持つ読者がその節を読み取って頭の中にモデルを作る。
満たさなければ文書を reject すべき受け入れの条件と、受け入れた文書どうしを比べるコストの2段からなる。
文書を書き換えたときに読む費用がどう変わるかの定理も、ここに置く。 -/

namespace Knowledge.Documentation

open Knowledge.InformationArchitecture (Block)

open Knowledge.Discipline (NoWorse Accepts)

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
  ∀ g ∈ r.purposes, ∀ t, g.needs t → ∃ p, K.Holds p ∧ p.topic = t

/-! ## 受け入れの条件 -/

/-- 意味を保つ。書き手の内容のどの事柄も、どこかの節の本文が述べ、内容にない事柄を述べる節がない。
必要な事柄の省略や、内容にないことの断定を防ぐ。読み手によらず、文章そのものについて決まる。 -/
def Writer.Faithful (w : Writer) : Document → Prop :=
  Accepts fun d =>
    (∀ p ∈ w.content.points, ∃ s ∈ d.sections, s.States p) ∧
      ∀ s ∈ d.sections, ∀ p, s.States p → p ∈ w.content.points

/-- 目的を果たせる。読者が文書を読み終えたモデルで、書き手の内容を理解し、その上で役割の目的を果たせることがある。
理解すると、モデルに書き手の内容の事柄が加わる。そのモデルが、役割が必要とする話題を網羅していればよい。
理解しないまま、もともと知っていたことや誤解で目的を果たしても、文書が伝えたことにはならない。 -/
def Reader.Fulfills (R : Reader) (w : Writer) : Document → Prop :=
  Accepts fun d => ∃ K, R.reads d K ∧ K.Understands w ∧ R.role.Fulfilled K

/-- 受け入れられる。書き手の内容について意味を保ち、読者が読んで、内容を理解した上で目的を果たせる。満たさなければ reject する。 -/
def Document.Acceptable (w : Writer) (R : Reader) : Document → Prop :=
  Accepts fun d => w.Faithful d ∧ R.Fulfills w d

/-! ## コスト

種類に従って書き、種類を期待して読むこと、読者が知っていそうな語で書き、語彙を広げながら読むことは、
情報伝達のコストを下げる。 -/

/-- 種類に従って書く。文書が書き手の種類の文書として出され、種類に従う。 -/
def Writer.Follows (w : Writer) (d : Document) : Prop :=
  d.genre = w.genre ∧ d.Conforms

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

/-- 読む費用。ブロックの木の費用に、種類の費用と語彙の費用を加えたもの。 -/
noncomputable def Reader.totalCost (R : Reader) (d : Document) : Nat :=
  R.treeCost d + R.genreCost d + R.vocabularyCost d

/-- 優先する。どちらも受け入れられ、読者 `R` にとって `d₂` は `d₁` より読む費用が大きい（程度）。 -/
def Reader.Prefers (R : Reader) (w : Writer) (d₁ d₂ : Document) : Prop :=
  d₁.Acceptable w R ∧ d₂.Acceptable w R ∧ ¬NoWorse R.totalCost d₂ d₁

/-! ## 読む費用についての定理

文書を書き換えたとき、読者にとっての読む費用がどう変わるか。
仮定からの帰結であり、具体的な文書が仮定を満たすかは別に確かめる。 -/

namespace Reader

variable (R : Reader)

/-! ### 読む費用 -/

/-- 節一つを読む費用は、読む費用を超えない。 -/
theorem blockCost_le_totalCost {d : Document} {s : Section} (hs : s ∈ d.sections) :
    R.blockCost s ≤ R.totalCost d := by
  have := R.blockCost_le_treeCost hs
  simp only [Reader.totalCost]
  omega

/-- 節が一つでもある文書は、読む費用が正である。 -/
theorem totalCost_pos {d : Document} (h : d.sections ≠ []) : 0 < R.totalCost d := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  exact Nat.lt_of_lt_of_le (R.blockCost_pos s) (R.blockCost_le_totalCost hs)

/-! ### 種類 -/

/-- 種類に従う文書は、種類の費用がかからない。 -/
theorem genreCost_eq_zero_of_conforms (d : Document) (h : d.Conforms) : R.genreCost d = 0 := by
  simp [Reader.genreCost, h]

/-- 種類を期待する読者にとって、ブロックの木の費用と語彙の費用が同じで種類に従わない文書は、種類に従う文書より、
読む費用が大きい（程度）。種類に従わないときの費用が正で、その分だけ高くなる。 -/
theorem totalCost_lt_of_conforms (d d' : Document) (h : d.Conforms) (hdev : ¬d'.Conforms)
    (hexp : R.expects d'.genre) (hsur : 0 < R.surprise)
    (hb : R.treeCost d = R.treeCost d') (hv : R.vocabularyCost d = R.vocabularyCost d') :
    ¬NoWorse R.totalCost d' d := by
  apply Nat.not_le.mpr
  have h0 := R.genreCost_eq_zero_of_conforms d h
  have h1 : R.genreCost d' = R.surprise := by simp [Reader.genreCost, hexp, hdev]
  simp only [Reader.totalCost, h0, h1, hb, hv]
  omega

/-! ### 語彙 -/

/-- 知らない語がない文書は、語彙の費用がかからない。 -/
theorem vocabularyCost_eq_zero (d : Document) (h : d.unfamiliar R.initial = []) : R.vocabularyCost d = 0 := by
  simp [Reader.vocabularyCost, h]

/-- 読者による優劣の逆転。専門用語で短く書いた文書 `eₛ` と、既知の言葉で長く書いた文書 `eₗ` について、
どちらも種類に従い、ブロックの木の費用は `rₛ < rₗ` とする。熟練者はどちらの語も知っており、
初心者は `eₛ` に知らない語が `k` 個あり、`eₗ` の語はどれも知っている。`rₗ < rₛ + 初心者の lookup × k` なら、
熟練者には `eₗ` が `eₛ` より、初心者には `eₛ` が `eₗ` より高い（程度）。文書の短さだけから、読者を問わない優劣は決まらない。 -/
theorem cost_reverses (expert novice : Reader) (eₛ eₗ : Document) (rₛ rₗ k : Nat)
    (hcs : eₛ.Conforms) (hcl : eₗ.Conforms)
    (hes : expert.treeCost eₛ = rₛ) (hel : expert.treeCost eₗ = rₗ)
    (hns : novice.treeCost eₛ = rₛ) (hnl : novice.treeCost eₗ = rₗ)
    (hus : eₛ.unfamiliar expert.initial = []) (hul : eₗ.unfamiliar expert.initial = [])
    (hks : (eₛ.unfamiliar novice.initial).length = k) (hkl : eₗ.unfamiliar novice.initial = [])
    (h₁ : rₛ < rₗ) (h₂ : rₗ < rₛ + novice.lookup * k) :
    ¬NoWorse expert.totalCost eₗ eₛ ∧ ¬NoWorse novice.totalCost eₛ eₗ := by
  rw [NoWorse, NoWorse, Nat.not_le, Nat.not_le]
  simp only [Reader.totalCost, genreCost_eq_zero_of_conforms _ _ hcs, genreCost_eq_zero_of_conforms _ _ hcl,
    Reader.vocabularyCost, hus, hul, hks, hkl, hes, hel, hns, hnl, List.length_nil, Nat.mul_zero]
  omega

end Reader

end Knowledge.Documentation
