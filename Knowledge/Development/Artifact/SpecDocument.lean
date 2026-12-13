import Knowledge.Development.Artifact.SingleSource

/-! # 仕様のドキュメント

仕様の項目を、どの種類のドキュメントの、どの節に書き、どう参照するか。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)
open Knowledge.Documentation

/-! ## 仕様の項目 -/

/-- 仕様の項目。ドキュメントに正本を持つべきもの。 -/
inductive Artifact.Spec.Item where
  | actor (x : Actor)             -- アクター
  | useCase (u : UseCase)         -- ユースケース
  | behavior (b : Behavior)       -- 期待される振る舞い
  | requirement (r : Requirement) (b : Requirement.Basis)  -- 要件（出どころごと）
  | constraint (c : Constraint)   -- 制約
  | rule (u : Rule)               -- ルール

/-- 項目が言う事実。 -/
noncomputable opaque Artifact.Spec.Item.fact : Artifact.Spec.Item → Fact

/-- 要件の出どころの項目。振る舞いか制約。 -/
def Requirement.Basis.item : Requirement.Basis → Artifact.Spec.Item
  | .behavior b => .behavior b
  | .constraint c => .constraint c

/-- 断面の仕様の項目（アクター・ユースケース・期待される振る舞い・要件・制約・ルール）。要件は、出どころごとに一つの項目とする。 -/
def Artifact.specItems (a : Artifact) : List Artifact.Spec.Item :=
  a.spec.actors.map .actor ++ a.spec.useCases.map .useCase ++ a.spec.behaviors.map .behavior ++
    a.spec.requirements.flatMap (fun r => r.basis.map (.requirement r)) ++ a.spec.constraints.map .constraint ++ a.spec.rules.map .rule

/-- `f.Historical` は「事実 `f` が、断面ではなく、断面の移り変わりについての事実である」（経緯や決定の記録）。 -/
opaque Fact.Historical : Fact → Prop

/-- ドキュメントは今の断面だけを書く。どのドキュメントも、経緯や決定の記録を持たない（条件の段）。
経緯は、リポジトリの記録（Issue・PR）が持つ。 -/
def Artifact.DocumentsCurrent : Artifact → Prop :=
  Accepts fun a => ∀ d ∈ a.documents, ∀ f, (Place.document d).Has f → ¬f.Historical

/-! ## 仕様のドキュメントの種類と読者 -/

/-- 項目が答える問い。 -/
def Artifact.Spec.Item.question : Artifact.Spec.Item → Topic
  | .actor _ => Actor.Reader.Question.who
  | .useCase _ => UseCase.Reader.Question.scenario
  | .behavior _ => Behavior.Reader.Question.expected
  | .requirement _ _ => Requirement.Reader.Question.done
  | .constraint _ => Constraint.Reader.Question.constraint
  | .rule _ => Rule.Reader.Question.rule

/-- 仕様のドキュメントの種類の別。 -/
inductive Artifact.Spec.Kind where
  | actor       -- アクター
  | behavior    -- 期待される振る舞い
  | useCase     -- ユースケース
  | constraint  -- 制約
  | rule        -- ルール
  deriving DecidableEq

/-- 項目を書くドキュメントの種類の別。要件は、出どころの種類のドキュメントに書く。 -/
def Artifact.Spec.Item.kind : Artifact.Spec.Item → Artifact.Spec.Kind
  | .actor _ => .actor
  | .behavior _ | .requirement _ (.behavior _) => .behavior
  | .useCase _ => .useCase
  | .requirement _ (.constraint _) => .constraint
  | .constraint _ => .constraint
  | .rule _ => .rule

/-- 仕様のドキュメントの種類。種類の別ごとに、その項目の節が定める種類を引く。 -/
def Artifact.Spec.Kind.genre : Artifact.Spec.Kind → Genre
  | .actor => Actor.genre
  | .behavior => Behavior.genre
  | .useCase => UseCase.genre
  | .constraint => Constraint.genre
  | .rule => Rule.genre

/-- 仕様を読む人の目的。今の仕様を知るために、仕様のどの種類のドキュメントの働きが答える問いにも、答えが要る。 -/
def Artifact.Spec.Reader.purpose : Purpose where
  needs t := ∃ k : Artifact.Spec.Kind, ∃ m ∈ k.genre.moves, m.answers t

/-- 仕様のドキュメントの読者の役割 -/
def Artifact.Spec.reader : Role :=
  ⟨[Artifact.Spec.Reader.purpose], by simp⟩

/-- どの項目にも、その種類のドキュメントに、項目の問いに答える働きがある。 -/
theorem Artifact.Spec.Item.question_answered (x : Artifact.Spec.Item) :
    ∃ m ∈ x.kind.genre.moves, m.answers x.question := by
  rcases x with _ | _ | _ | ⟨_, _ | _⟩ | _ | _ <;> simp [Artifact.Spec.Item.kind, Artifact.Spec.Kind.genre, Artifact.Spec.Item.question,
    Actor.genre, Behavior.genre, UseCase.genre, Constraint.genre, Rule.genre,
    Actor.Move.actor, Requirement.Move.requirements,
    Behavior.Move.factors, Behavior.Move.guard, Behavior.Move.expected, UseCase.Move.scenario,
    Constraint.Move.constraint, Constraint.Move.origin, Rule.Move.rule, Rule.Move.ruleBasis]

/-- `x.StatedIn s` は「節 `s` が、仕様の項目 `x` を述べている」。 -/
opaque Artifact.Spec.Item.StatedIn : Artifact.Spec.Item → Section → Prop

/-- 項目が、ドキュメントの然るべき節に書かれている。ドキュメントが項目の種類のもので、項目の事実を持ち、
項目の問いに答える働きの節が、項目を述べている。 -/
def Artifact.Spec.Item.PlacedIn (x : Artifact.Spec.Item) (d : Document) : Prop :=
  d.genre = x.kind.genre ∧ (Place.document d).Has x.fact ∧
    ∃ s ∈ d.sections, ∃ m, s.Indicates d.genre m ∧ m.answers x.question ∧ x.StatedIn s

/-- 仕様が、種類ごとのドキュメントで読める（条件の段）。仕様のどの項目も、断面のドキュメントのどれかの、然るべき節に書かれている。
どの要件も、出どころと同じドキュメントに書かれている。 -/
def Artifact.SpecInGenres : Artifact → Prop :=
  Accepts fun a => (∀ x ∈ a.specItems, ∃ d ∈ a.documents, x.PlacedIn d) ∧
    ∀ r ∈ a.spec.requirements, ∀ b ∈ r.basis,
      ∃ d ∈ a.documents, (Artifact.Spec.Item.requirement r b).PlacedIn d ∧ b.item.PlacedIn d

/-- 抽象度が揃い、仕様が種類ごとのドキュメントで読め、仕様の項目がどのソースより抽象度が高ければ、仕様の項目はどれも、
ドキュメントに正本があり、ソースには写しがない。ドキュメントとソースのずれは、写しのずれではなく、正しさや適合の問題になる。 -/
theorem Artifact.SpecInGenres.not_in_sources {a : Artifact} (hl : a.Leveled) (hd : a.SpecInGenres)
    (habove : ∀ x ∈ a.specItems, ∀ s ∈ a.sources, (Place.source s).level < x.fact.level) :
    ∀ x ∈ a.specItems, (∃ d ∈ a.documents, (Place.document d).Has x.fact) ∧
      ∀ s ∈ a.sources, ¬(Place.source s).Has x.fact := by
  intro x hx
  refine ⟨(hd.1 x hx).imp fun _ ⟨hm, hp⟩ => ⟨hm, hp.2.1⟩, fun s hs hf => ?_⟩
  have he := hl _ ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) _ hf
  exact absurd (habove x hx s hs) (by omega)

/-! ## 仕様のドキュメントの参照 -/

/-- 依存の順の段。アクターがいちばん下で、期待される振る舞い・制約がその上、振る舞いを名前で指すユースケースがさらに上、
ルールがいちばん上。同じ段のものは、互いを参照しない。 -/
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

/-- 下へだけ参照する断面では、ルールでない項目を書いたドキュメント（期待される振る舞いやユースケースなど）は、ルールを参照しない。 -/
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
