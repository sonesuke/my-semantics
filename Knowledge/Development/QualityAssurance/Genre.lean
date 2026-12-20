import Knowledge.Development.Artifact.SpecDocument

/-! # 検査設計の文書 -/

namespace Knowledge.Development

open Knowledge.Documentation
open Knowledge.Discipline (Accepts)

/-- 対象。対の文書を指し、どの仕様を確かめるかを示す。 -/
def TestDesign.Move.target : Move where
  name := "対象"
  answers t := t = ⟨"どの仕様を確かめるか"⟩
  style s := s.diction.Concrete

/-- 検査項目。受け持ちと手段を並べて読めるようにする。 -/
def TestDesign.Move.items : Move where
  name := "検査項目"
  answers t := t = ⟨"どこをどの手段で確かめるか"⟩
  style s := s.diction.Concrete ∧ s.format.Tabular

/-- 覆わない部分。省く組と理由を結ぶ。すべて覆うときは省いてよい。 -/
def TestDesign.Move.omissions : Move where
  name := "覆わない部分"
  answers t := t = ⟨"どこをなぜ確かめないか"⟩
  style s := s.diction.Concrete ∧ s.constructions.Connective
  optional := true

/-- 判断。項目ごとにその手段で十分と考えた理由を示す。 -/
def TestDesign.Move.judgment : Move where
  name := "判断"
  answers t := t = ⟨"なぜその手段で十分か"⟩
  style s := s.constructions.Connective

/-- 検査設計の種類。判断の前に、確かめる部分と省く部分の両方を読めるようにする。 -/
def TestDesign.genre : Genre :=
  ⟨[Move.target, Move.items, Move.omissions, Move.judgment], fun ss =>
    Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。覆わない部分を省ける。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["対象", "検査項目", "判断"]) :
    (Document.mk TestDesign.genre ss).Ordered := by
  simp only [Document.Ordered, TestDesign.genre, h]; decide

/-- 検算。判断は省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["対象", "検査項目", "覆わない部分"]) :
    ¬(Document.mk TestDesign.genre ss).Ordered := by
  simp only [Document.Ordered, TestDesign.genre, h]; decide

/-- 検算。覆わない部分を示すときは、判断よりも先に示す。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["対象", "検査項目", "判断", "覆わない部分"]) :
    ¬(Document.mk TestDesign.genre ss).Ordered := by
  simp only [Document.Ordered, TestDesign.genre, h]; decide

/-- 対象が書かれた文書を、仕様の項目からたどる。 -/
def TestDesign.Target.item : TestDesign.Target → Artifact.Spec.Item
  | .behavior b => .behavior b
  | .useCase u => .useCase u
  | .constraint c => .constraint c

/-- 検査設計の対象の節が指す文書。 -/
opaque TestDesign.RefersTo : Document → Document → Prop

/-- 文書が検査項目と判断を述べ、省いた組があれば理由も述べている。 -/
opaque TestDesign.StatedIn : TestDesign → Document → Prop

/-- 文書が要件に触れる。 -/
opaque TestDesign.Mentions : Document → Requirement → Prop

/-- 対の文書。同じ文書に載る操作をまとめて受け持ち、水準を含め二つの文書を通して語を揃える。
要件は検査の対象ではないので、文書が触れる要件は、文書が述べる設計が理由を添えた観測できない要件に限り、添えた理由はどれも文書で読める。 -/
def Artifact.DesignPair (a : Artifact) (spec design : Document) : Prop :=
  design.Conforms ∧
  (∀ d ∈ a.spec.testDesigns, d.target.item.PlacedIn spec ↔ d.StatedIn design) ∧
  (∀ d ∈ a.spec.testDesigns, d.StatedIn design → ∀ x, (¬∃ i ∈ d.items, i.Covers x) →
    TestDesign.Move.omissions.name ∈ design.sections.map (·.heading)) ∧
  (∀ r, TestDesign.Mentions design r ↔
    ¬r.Observable ∧ ∃ d ∈ a.spec.testDesigns, d.StatedIn design ∧ ∃ j, d.unobservable r = some j) ∧
  Diction.NoRephrasing ((spec.sections ++ design.sections).map (·.style.diction))

/-- 検査設計の文書が触れる要件は、観測できず、文書が述べる設計が観測できない理由を添えた要件だけである。 -/
theorem Artifact.DesignPair.mentions {a : Artifact} {spec design : Document} (h : a.DesignPair spec design)
    {r : Requirement} (hm : TestDesign.Mentions design r) :
    ¬r.Observable ∧ ∃ d ∈ a.spec.testDesigns, d.StatedIn design ∧ ∃ j, d.unobservable r = some j :=
  (h.2.2.2.1 r).mp hm

/-- 検算。観測できる要件は、検査設計の文書に出てこない。 -/
example {a : Artifact} {spec design : Document} (h : a.DesignPair spec design) {r : Requirement} (ho : r.Observable) :
    ¬TestDesign.Mentions design r :=
  fun hm => (h.mentions hm).1 ho

/-- 対象の文書。検査設計と対にする三種類に限る。 -/
def TestDesign.Subject (d : Document) : Prop :=
  d.genre = Behavior.genre ∨ d.genre = UseCase.genre ∨ d.genre = Constraint.genre

/-- 文書の対が一対一である（条件の段）。両方向から存在と一意性を問い、相手のない文書も退ける。 -/
def Artifact.DesignsPaired : Artifact → Prop :=
  Accepts fun a =>
    (∀ s ∈ a.documents, TestDesign.Subject s →
      ∃ d ∈ a.documents, d.genre = TestDesign.genre ∧ TestDesign.RefersTo d s ∧
        ∀ e ∈ a.documents, e.genre = TestDesign.genre → TestDesign.RefersTo e s → e = d) ∧
    (∀ d ∈ a.documents, d.genre = TestDesign.genre →
      ∃ s ∈ a.documents, TestDesign.Subject s ∧ TestDesign.RefersTo d s ∧ a.DesignPair s d ∧
        ∀ t, TestDesign.RefersTo d t → t = s)

/-- 対象の文書に載る仕様の項目は、対の検査設計の文書からもたどれる。 -/
theorem Artifact.DesignsPaired.stated {a : Artifact} (h : a.DesignsPaired)
    {s : Document} (hs : s ∈ a.documents) (ht : TestDesign.Subject s) :
    ∃ d ∈ a.documents, d.genre = TestDesign.genre ∧ TestDesign.RefersTo d s ∧
      ∀ p ∈ a.spec.testDesigns, p.target.item.PlacedIn s → p.StatedIn d := by
  obtain ⟨d, hd, hg, hr, _⟩ := h.1 s hs ht
  obtain ⟨_, _, _, _, hp, hu⟩ := h.2 d hd hg
  rw [← hu s hr] at hp
  exact ⟨d, hd, hg, hr, fun p hm => (hp.2.1 p hm).mp⟩

end Knowledge.Development
