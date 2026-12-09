import Knowledge.Development.Artifact.Reader

/-! # 仕様のドキュメントの種類

仕様の項目を、どの種類のドキュメントの、どの節に書くかを定める。読者の役割と問いは `Reader.lean` に置く。
文書の知識（Documentation）を、断面の仕様に当てはめる。Issue と PR の文書の種類（`Issue.genre`・`AnyPullRequest.genre`）と並ぶ。
種類は、アクター・期待される振る舞い・ユースケース・制約・設計ルールの五つ。要求と、そのユースケースと、それから導かれた要件は、
同じユースケースのドキュメントに書く。ユースケースは振る舞いを畳み込む使い方なので、ユースケースのドキュメントは、
振る舞いを書き写さずに名前で参照し、始まりの状態・振る舞いの列・期待値を書く。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/

namespace Knowledge.Development

open Knowledge.Documentation
open Knowledge.Discipline (Accepts)

/-! ## 種類の別 -/

/-- 仕様のドキュメントの種類の別。 -/
inductive Artifact.Spec.Kind where
  | actor       -- アクター
  | behavior    -- 期待される振る舞い
  | useCase     -- ユースケース（要求と、そのユースケースと、それから導かれた要件）
  | constraint  -- 制約
  | rule        -- 設計ルール
  deriving DecidableEq

/-- 項目を書くドキュメントの種類の別。要求とユースケースと要件は、ユースケースのドキュメントに書く。 -/
def Artifact.Spec.Item.kind : Artifact.Spec.Item → Artifact.Spec.Kind
  | .actor _ => .actor
  | .behavior _ => .behavior
  | .need _ | .useCase _ | .requirement _ => .useCase
  | .constraint _ => .constraint
  | .rule _ => .rule

/-! ## 働き -/

/-- アクター。誰が成果物を使うのかを、具体的に示す。 -/
def Artifact.Spec.Move.actor : Move where
  name := "アクター"
  answers t := t = Artifact.Spec.Reader.Question.who
  style s := s.diction.Concrete

/-- ユースケース。〈アクター〉が〈何か〉する、を示す（要求。〈何か〉は目的）。 -/
def Artifact.Spec.Move.useCase : Move where
  name := "ユースケース"
  answers t := t = Artifact.Spec.Reader.Question.act
  style s := s.diction.Concrete

/-- 因子と水準。状態を形づくる因子と、それぞれがとる水準を、表で示す。 -/
def Artifact.Spec.Move.factors : Move where
  name := "因子と水準"
  answers t := t = Artifact.Spec.Reader.Question.factors
  style s := s.format.Tabular

/-- 期待値。振る舞い（操作）ごとに、引数の状態と、期待値（意図された新たな状態）を、表で示す。どの状態にも期待値がある。 -/
def Artifact.Spec.Move.expected : Move where
  name := "期待値"
  answers t := t = Artifact.Spec.Reader.Question.expected
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- 流れ。ユースケースごとに、始まりの状態と、振る舞いの列と、期待値（終わりの状態）を、表で示す。
振る舞いは名前で参照し、その期待値を書き写さない。 -/
def Artifact.Spec.Move.flow : Move where
  name := "流れ"
  answers t := t = Artifact.Spec.Reader.Question.flow
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- 要件。ユースケースが実現したと言えるかの条件を、一つずつ、満たされたかを判断できる形で、箇条書きで示す。
機能要件と非機能要件に分けない。 -/
def Artifact.Spec.Move.requirements : Move where
  name := "要件"
  answers t := t = Artifact.Spec.Reader.Question.done
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 制約。何が選べないのかを、具体的に示す。 -/
def Artifact.Spec.Move.constraint : Move where
  name := "制約"
  answers t := t = Artifact.Spec.Reader.Question.constraint
  style s := s.diction.Concrete

/-- 設計ルール。ソースが何に従うのかを、具体的に示す。 -/
def Artifact.Spec.Move.rule : Move where
  name := "設計ルール"
  answers t := t = Artifact.Spec.Reader.Question.rule
  style s := s.diction.Concrete

/-- 出どころ。設計ルールを決めた要件や制約を、箇条書きで示す（`Artifact.RulesGrounded`）。 -/
def Artifact.Spec.Move.ruleBasis : Move where
  name := "出どころ"
  answers t := t = Artifact.Spec.Reader.Question.ruleBasis
  style s := s.format.Bulleted

/-! ## 種類 -/

/-- 仕様のドキュメントの種類。期待される振る舞いは、因子と水準のあとに期待値を置く。ユースケースは、要求のあとに、
因子と水準と流れを置き、最後に要件を置く。設計ルールは、ルールのあとに出どころを置く。
どの種類も、Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Artifact.Spec.Kind.genre : Artifact.Spec.Kind → Genre
  | .actor => ⟨[Artifact.Spec.Move.actor], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .behavior => ⟨[Artifact.Spec.Move.factors, Artifact.Spec.Move.expected],
      fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .useCase => ⟨[Artifact.Spec.Move.useCase, Artifact.Spec.Move.factors, Artifact.Spec.Move.flow,
      Artifact.Spec.Move.requirements],
      fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .constraint => ⟨[Artifact.Spec.Move.constraint], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .rule => ⟨[Artifact.Spec.Move.rule, Artifact.Spec.Move.ruleBasis],
      fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- どの項目にも、その種類のドキュメントに、項目の問いに答える働きがある。 -/
theorem Artifact.Spec.Item.question_answered (x : Artifact.Spec.Item) :
    ∃ m ∈ x.kind.genre.moves, m.answers x.question := by
  cases x <;> simp [Artifact.Spec.Item.kind, Artifact.Spec.Kind.genre, Artifact.Spec.Item.question,
    Artifact.Spec.Move.actor, Artifact.Spec.Move.useCase, Artifact.Spec.Move.requirements,
    Artifact.Spec.Move.factors, Artifact.Spec.Move.expected, Artifact.Spec.Move.flow,
    Artifact.Spec.Move.constraint, Artifact.Spec.Move.rule, Artifact.Spec.Move.ruleBasis]

/-- 検算。ユースケースのドキュメントは、ユースケース・因子と水準・流れ・要件をこの順に持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "流れ", "要件"]) :
    (⟨Artifact.Spec.Kind.useCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Artifact.Spec.Kind.genre, h]; decide

/-- 検算。期待値の節を置いたユースケースのドキュメントは、種類に従わない（振る舞いの期待値を書き写さず、流れで名前を参照する）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "期待値", "要件"]) :
    ¬(⟨Artifact.Spec.Kind.useCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Artifact.Spec.Kind.genre, h]; decide

/-- 検算。期待値だけの期待される振る舞いのドキュメントは、種類に従わない（因子と水準を省けない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["期待値"]) :
    ¬(⟨Artifact.Spec.Kind.behavior.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Artifact.Spec.Kind.genre, h]; decide

/-- 検算。要件だけのユースケースのドキュメントは、種類に従わない（要件は、導いた要求と並べて書く）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要件"]) :
    ¬(⟨Artifact.Spec.Kind.useCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Artifact.Spec.Kind.genre, h]; decide

/-- 検算。設計ルールのドキュメントは、出どころを省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["設計ルール"]) :
    ¬(⟨Artifact.Spec.Kind.rule.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Artifact.Spec.Kind.genre, h]; decide

/-! ## 項目を書く場所 -/

/-- `x.StatedIn s` は「節 `s` が、仕様の項目 `x` を述べている」。 -/
opaque Artifact.Spec.Item.StatedIn : Artifact.Spec.Item → Section → Prop

/-- 種類 `k` のドキュメントに、種類 `k'` の項目を書ける。同じ種類のとき。
ユースケースのドキュメントも、期待される振る舞いは書かず、名前で参照する。 -/
def Artifact.Spec.Kind.Holds (k k' : Artifact.Spec.Kind) : Prop :=
  k = k'

/-- 項目が、ドキュメントの然るべき節に書かれている。ドキュメントが項目を書ける種類のもので、項目の事実を持ち、
項目の問いに答える働きの節が、項目を述べている。 -/
def Artifact.Spec.Item.PlacedIn (x : Artifact.Spec.Item) (d : Document) : Prop :=
  (∃ k : Artifact.Spec.Kind, d.genre = k.genre ∧ k.Holds x.kind) ∧ (Place.document d).Has x.fact ∧
    ∃ s ∈ d.sections, ∃ m, s.Indicates d.genre m ∧ m.answers x.question ∧ x.StatedIn s

/-- 仕様が、種類ごとのドキュメントで読める（条件の段）。仕様のどの項目も、断面のドキュメントのどれかの、然るべき節に書かれている。
どの要件も、それを導いた要求の一つと、同じユースケースのドキュメントに書かれている。
どの要求のユースケースも、その要求と同じユースケースのドキュメントに書かれている。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/
def Artifact.SpecInGenres : Artifact → Prop :=
  Accepts fun a => (∀ x ∈ a.specItems, ∃ d ∈ a.documents, x.PlacedIn d) ∧
    (∀ r ∈ a.requirements, ∃ n ∈ a.derivedFrom r, n ∈ a.needs ∧
      ∃ d ∈ a.documents, (Artifact.Spec.Item.requirement r).PlacedIn d ∧ (Artifact.Spec.Item.need n).PlacedIn d) ∧
    ∀ n ∈ a.needs, ∀ u ∈ n.useCases, ∃ d ∈ a.documents,
      (Artifact.Spec.Item.need n).PlacedIn d ∧ (Artifact.Spec.Item.useCase u).PlacedIn d

/-- 仕様が種類ごとのドキュメントで読めれば、仕様はドキュメントで読める。 -/
theorem Artifact.SpecInGenres.specDocumented {a : Artifact} (h : a.SpecInGenres) : a.SpecDocumented :=
  fun x hx => (h.1 x hx).imp fun _ ⟨hd, hp⟩ => ⟨hd, hp.2.1⟩

/-- 仕様が種類ごとのドキュメントで読めれば、どの要件も断面の要求から導かれている。 -/
theorem Artifact.SpecInGenres.derived {a : Artifact} (h : a.SpecInGenres) : a.Derived :=
  fun r hr => (h.2.1 r hr).imp fun _ ⟨hn, hm, _⟩ => ⟨hn, hm⟩

/-! ## 参照

仕様のドキュメントは、互いを参照する。ユースケースにはアクターが登場して振る舞いを当て、設計ルールは要件や制約から決まる。
参照は依存の順に沿って下へだけ向け、名前で指すだけで、参照先の事実を書き写さない。逆向きの参照や循環が入らず、
どの項目も正本が一つになる（`Artifact.SingleSource`）。 -/

/-- 依存の順の段。アクターがいちばん下で、期待される振る舞い・制約がその上、振る舞いを畳み込むユースケース（要求と要件）がさらに上、
設計ルールがいちばん上。同じ段のものは、互いを参照しない。 -/
def Artifact.Spec.Kind.rank : Artifact.Spec.Kind → Nat
  | .actor => 0
  | .behavior | .constraint => 1
  | .useCase => 2
  | .rule => 3

/-- `y.ReferredBy d` は「仕様の項目 `y` が、ドキュメント `d` から名前で参照されている」。 -/
opaque Artifact.Spec.Item.ReferredBy : Artifact.Spec.Item → Document → Prop

/-- 項目 `x` を書いたドキュメントが、項目 `y` を参照する。 -/
def Artifact.Spec.Item.RefersTo (a : Artifact) (x y : Artifact.Spec.Item) : Prop :=
  ∃ d ∈ a.documents, x.PlacedIn d ∧ y.ReferredBy d

/-- 仕様のドキュメントは、下の項目を名前で参照する（条件の段）。項目を書いたドキュメントが参照するのは、
依存の順でその項目より下の項目だけで、参照先の事実を持たず（写しを作らず）、参照先は断面の項目で、断面のドキュメントに書かれている（参照が切れていない）。 -/
def Artifact.SpecReferencesDown : Artifact → Prop :=
  Accepts fun a => ∀ x ∈ a.specItems, ∀ d ∈ a.documents, x.PlacedIn d → ∀ y : Artifact.Spec.Item, y.ReferredBy d →
    y.kind.rank < x.kind.rank ∧ ¬(Place.document d).Has y.fact ∧ y ∈ a.specItems ∧ ∃ d' ∈ a.documents, y.PlacedIn d'

/-- 下へだけ参照する断面では、参照先の項目は、参照元の項目より下の段にある。 -/
theorem Artifact.SpecReferencesDown.rank_lt {a : Artifact} (h : a.SpecReferencesDown) {x y : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind.rank < x.kind.rank := by
  obtain ⟨d, hd, hp, hy⟩ := hr
  exact (h x hx d hd hp y hy).1

/-- 下へだけ参照する断面では、ユースケースのドキュメントは、設計ルールを参照しない。 -/
theorem Artifact.SpecReferencesDown.useCase_not_rule {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) (hk : x.kind = .useCase)
    (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind ≠ .rule := by
  intro hy
  have := h.rank_lt hx hr
  rw [hk, hy] at this
  exact absurd this (by decide)

/-- 下へだけ参照する断面では、設計ルールでない項目を書いたドキュメント（期待される振る舞いやユースケースなど）は、設計ルールを参照しない。 -/
theorem Artifact.SpecReferencesDown.not_rule {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) (hk : x.kind ≠ .rule)
    (hr : Artifact.Spec.Item.RefersTo a x y) : y.kind ≠ .rule := by
  intro hy
  have hlt := h.rank_lt hx hr
  rw [hy] at hlt
  cases hxk : x.kind <;> simp [hxk, Artifact.Spec.Kind.rank] at hlt hk

/-- 下へだけ参照する断面では、参照先も断面の項目である。 -/
theorem Artifact.SpecReferencesDown.mem {a : Artifact} (h : a.SpecReferencesDown) {x y : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) (hr : Artifact.Spec.Item.RefersTo a x y) : y ∈ a.specItems := by
  obtain ⟨d, hd, hp, hy⟩ := hr
  exact (h x hx d hd hp y hy).2.2.1

/-- 下へだけ参照する断面では、参照をたどっても元の項目に戻らない（循環がない）。参照先も断面の項目なので、段が下がり続ける。 -/
theorem Artifact.SpecReferencesDown.acyclic {a : Artifact} (h : a.SpecReferencesDown) {x : Artifact.Spec.Item}
    (hx : x ∈ a.specItems) : ¬Relation.TransGen (Artifact.Spec.Item.RefersTo a) x x := by
  have key : ∀ y z, Relation.TransGen (Artifact.Spec.Item.RefersTo a) y z → y ∈ a.specItems →
      z ∈ a.specItems ∧ z.kind.rank < y.kind.rank := by
    intro y z hyz
    induction hyz with
    | single hr => exact fun hy => ⟨h.mem hy hr, h.rank_lt hy hr⟩
    | tail _ hr ih =>
      intro hy
      obtain ⟨hb, hlt⟩ := ih hy
      exact ⟨h.mem hb hr, Nat.lt_trans (h.rank_lt hb hr) hlt⟩
  exact fun hc => Nat.lt_irrefl _ (key x x hc hx).2

/-- 下へだけ参照する断面では、参照するドキュメントは、参照先の項目の事実を持たない（写しにならない）。 -/
theorem Artifact.SpecReferencesDown.not_copy {a : Artifact} (h : a.SpecReferencesDown)
    {x y : Artifact.Spec.Item} (hx : x ∈ a.specItems) {d : Document} (hd : d ∈ a.documents)
    (hp : x.PlacedIn d) (hy : y.ReferredBy d) : ¬(Place.document d).Has y.fact :=
  (h x hx d hd hp y hy).2.1

end Knowledge.Development
