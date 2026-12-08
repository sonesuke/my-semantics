import Knowledge.Development.Artifact.Reader

/-! # 仕様のドキュメントの種類

仕様の項目を、どの種類のドキュメントの、どの節に書くかを定める。読者の役割と問いは `Reader.lean` に置く。
文書の知識（Documentation）を、断面の仕様に当てはめる。Issue と PR の文書の種類（`Issue.genre`・`AnyPullRequest.genre`）と並ぶ。
種類は、アクター・ユースケース・制約・設計ルールの四つ。要求と、それから導かれた要件は、同じユースケースのドキュメントに書く。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/

namespace Knowledge.Development

open Knowledge.Documentation
open Knowledge.Discipline (Accepts)

/-! ## 種類の別 -/

/-- 仕様のドキュメントの種類の別。 -/
inductive Artifact.Spec.Kind where
  | actor       -- アクター
  | useCase     -- ユースケース（要求と、それから導かれた要件）
  | constraint  -- 制約
  | rule        -- 設計ルール
  deriving DecidableEq

/-- 項目を書くドキュメントの種類の別。要求と要件は、ユースケースのドキュメントに書く。 -/
def Artifact.Spec.Item.kind : Artifact.Spec.Item → Artifact.Spec.Kind
  | .actor _ => .actor
  | .need _ | .requirement _ => .useCase
  | .constraint _ => .constraint
  | .rule _ => .rule

/-! ## 働き -/

/-- アクター。誰が成果物を使うのかを、具体的に示す。 -/
def Artifact.Spec.Move.actor : Move where
  name := "アクター"
  answers t := t = Artifact.Spec.Reader.Question.who
  style s := s.diction.Concrete

/-- ユースケース。〈アクター〉が〈何か〉する、を示す（要求）。 -/
def Artifact.Spec.Move.useCase : Move where
  name := "ユースケース"
  answers t := t = Artifact.Spec.Reader.Question.act
  style s := s.diction.Concrete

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

/-- 仕様のドキュメントの種類。ユースケースは、要求のあとに要件を置く。設計ルールは、ルールのあとに出どころを置く。
どの種類も、Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Artifact.Spec.Kind.genre : Artifact.Spec.Kind → Genre
  | .actor => ⟨[Artifact.Spec.Move.actor], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .useCase => ⟨[Artifact.Spec.Move.useCase, Artifact.Spec.Move.requirements],
      fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .constraint => ⟨[Artifact.Spec.Move.constraint], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩
  | .rule => ⟨[Artifact.Spec.Move.rule, Artifact.Spec.Move.ruleBasis],
      fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- どの項目にも、その種類のドキュメントに、項目の問いに答える働きがある。 -/
theorem Artifact.Spec.Item.question_answered (x : Artifact.Spec.Item) :
    ∃ m ∈ x.kind.genre.moves, m.answers x.question := by
  cases x <;> simp [Artifact.Spec.Item.kind, Artifact.Spec.Kind.genre, Artifact.Spec.Item.question,
    Artifact.Spec.Move.actor, Artifact.Spec.Move.useCase, Artifact.Spec.Move.requirements,
    Artifact.Spec.Move.constraint, Artifact.Spec.Move.rule, Artifact.Spec.Move.ruleBasis]

/-- 検算。ユースケースのドキュメントは、ユースケースと要件をこの順に持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "要件"]) :
    (⟨Artifact.Spec.Kind.useCase.genre, ss⟩ : Document).Ordered := by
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

/-- 項目が、ドキュメントの然るべき節に書かれている。ドキュメントが項目の種類のもので、項目の事実を持ち、
項目の問いに答える働きの節が、項目を述べている。 -/
def Artifact.Spec.Item.PlacedIn (x : Artifact.Spec.Item) (d : Document) : Prop :=
  d.genre = x.kind.genre ∧ (Place.document d).Has x.fact ∧
    ∃ s ∈ d.sections, ∃ m, s.Indicates d.genre m ∧ m.answers x.question ∧ x.StatedIn s

/-- 仕様が、種類ごとのドキュメントで読める（条件の段）。仕様のどの項目も、断面のドキュメントのどれかの、然るべき節に書かれている。
どの要件も、それを導いた要求の一つと、同じユースケースのドキュメントに書かれている。
読者は、項目の種類から、どのドキュメントのどの節を読めばよいかが分かる。 -/
def Artifact.SpecInGenres : Artifact → Prop :=
  Accepts fun a => (∀ x ∈ a.specItems, ∃ d ∈ a.documents, x.PlacedIn d) ∧
    ∀ r ∈ a.requirements, ∃ n ∈ a.derivedFrom r, n ∈ a.needs ∧
      ∃ d ∈ a.documents, (Artifact.Spec.Item.requirement r).PlacedIn d ∧ (Artifact.Spec.Item.need n).PlacedIn d

/-- 仕様が種類ごとのドキュメントで読めれば、仕様はドキュメントで読める。 -/
theorem Artifact.SpecInGenres.specDocumented {a : Artifact} (h : a.SpecInGenres) : a.SpecDocumented :=
  fun x hx => (h.1 x hx).imp fun _ ⟨hd, hp⟩ => ⟨hd, hp.2.1⟩

/-- 仕様が種類ごとのドキュメントで読めれば、どの要件も断面の要求から導かれている。 -/
theorem Artifact.SpecInGenres.derived {a : Artifact} (h : a.SpecInGenres) : a.Derived :=
  fun r hr => (h.2 r hr).imp fun _ ⟨hn, hm, _⟩ => ⟨hn, hm⟩

end Knowledge.Development
