import Knowledge.Development.Verification.Model

/-! # 品質保証で確かめる要件

要件は検査の対象ではなく、出どころの振る舞いと制約から論証で導く（`Requirement.ArguedFrom`）。品質保証で要件が確かめられるのは、
論証が立ち、論証の根拠である断面にある出どころの振る舞いの組と制約を、検査項目がどれも覆うときである。

確かめられない要件は二つに分かれる。観測できるのに確かめられないのは、仕様の欠けか検査設計の欠けで、品質保証の不備である。
理由では許さず、仕様か検査設計を直す（条件の段）。本当に観測できない要件は、観測以外の根拠を理由に添える（逸脱＋理由の段）。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)

/-- 出どころの対象。出どころの振る舞いと制約を、検査設計の対象として見る。 -/
def Requirement.Basis.target : Requirement.Basis → TestDesign.Target
  | .behavior b => .behavior b
  | .constraint c => .constraint c

/-- 根拠を覆う。要件 `r` の出どころのうち仕様 `s` の断面にあるもの（`Requirement.Basis.Within`）ごとに、それを対象にする検査設計が
`s` にあり、その組をどれも検査項目が覆う。論証の根拠（`Requirement.ArguedFrom`）と同じく、断面にない出どころは求めない。
省略の理由（`TestDesign.omission`）を持つ組は、覆ったことにならない。 -/
def Requirement.GroundsCovered (r : Requirement) (s : Artifact.Spec) : Prop :=
  ∀ β ∈ r.basis, β.Within s.behaviors s.constraints →
    ∃ d ∈ s.testDesigns, d.target = β.target ∧ ∀ x, ∃ i ∈ d.items, i.Covers x

/-- 品質保証で確かめられる。成果物 `a` で、要件 `r` の論証が立ち、根拠の振る舞いの組と制約がどれも検査項目で覆われる。 -/
def Requirement.Assured (r : Requirement) (a : Artifact) : Prop :=
  r.ArguedFrom a ∧ r.GroundsCovered a.spec

/-- 品質保証で確かめられる要件は、検査項目がどれも成果物で満たされれば成り立つ。要件を直接確かめる項目は要らない。 -/
theorem Requirement.Assured.holds {r : Requirement} {a : Artifact} (h : r.Assured a)
    (hm : ∀ d ∈ a.spec.testDesigns, ∀ i ∈ d.items, i.Matches a) : r.Holds a := by
  refine h.1 fun β hβ hw => ?_
  obtain ⟨d, hd, ht, hc⟩ := h.2 β hβ hw
  cases β with
  | behavior b =>
    cases d with
    | mk target items omission descent overlap unobservable =>
      simp only [Requirement.Basis.target] at ht
      subst ht
      intro x
      obtain ⟨i, hi, hix⟩ := hc x
      cases i with
      | check cases m j => exact hm _ hd _ hi x hix
  | constraint c =>
    cases d with
    | mk target items omission descent overlap unobservable =>
      simp only [Requirement.Basis.target] at ht
      subst ht
      obtain ⟨i, hi, hix⟩ := hc ()
      cases i with
      | check cases m j => exact hm _ hd _ hi () hix

/-! ## 不備と逸脱 -/

/-- 観測できる要件は、品質保証で確かめられる（条件の段）。観測できるのに確かめられないのは、振る舞いの期待値が操作のあとの状態を
書ききっていないか（仕様の欠け）、根拠の組を検査設計が覆っていないかで、品質保証の不備である。理由を書いても通らない。
直すのは仕様か検査設計で、要件を直接確かめるテストを足すことではない。 -/
def Artifact.ObservableAssured : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.spec.requirements, r.Observable → r.Assured a

/-- 検査設計が断面にある出どころを対象にする。理由を認めるときと、承認者に示すときに同じ出どころを拾う。 -/
def TestDesign.TargetsBasis (d : TestDesign) (r : Requirement) (s : Artifact.Spec) : Prop :=
  ∃ β ∈ r.basis, β.Within s.behaviors s.constraints ∧ d.target = β.target

/-- 観測できない要件は、品質保証で確かめられるか、観測できない理由を持つ（逸脱＋理由の段）。理由は、断面にある出どころを対象にする検査設計に添える。
有限の観測では確かめきれないので、理由には観測以外の根拠を書く。理由が妥当かは、デプロイの承認者が出す断面を判断するときに認める。 -/
def Artifact.UnobservableJustified (a : Artifact) : Prop :=
  ∀ r ∈ a.spec.requirements, ¬r.Observable →
    Admits (r.Assured a) fun j =>
      ∃ d ∈ a.spec.testDesigns, d.TargetsBasis r a.spec ∧ d.unobservable r = some j

/-- 観測できる要件の、断面にある出どころの組は、検査設計で省けない。省略の理由（`TestDesign.omission`）があっても、どれかの検査項目が覆う。 -/
theorem Artifact.ObservableAssured.grounds_covered {a : Artifact} (h : a.ObservableAssured)
    {r : Requirement} (hr : r ∈ a.spec.requirements) (ho : r.Observable) {β : Requirement.Basis} (hβ : β ∈ r.basis)
    (hw : β.Within a.spec.behaviors a.spec.constraints) :
    ∃ d ∈ a.spec.testDesigns, d.target = β.target ∧ ∀ x, ∃ i ∈ d.items, i.Covers x :=
  (h r hr ho).2 β hβ hw

/-- 品質保証で確かめられないまま残る要件は、観測できず、断面にある出どころを対象にする検査設計に理由を添えた要件だけである。 -/
theorem Artifact.unassured_unobservable {a : Artifact} (ho : a.ObservableAssured) (hu : a.UnobservableJustified)
    {r : Requirement} (hr : r ∈ a.spec.requirements) (hn : ¬r.Assured a) :
    ¬r.Observable ∧ ∃ d ∈ a.spec.testDesigns, d.TargetsBasis r a.spec ∧ ∃ j, d.unobservable r = some j := by
  have hno : ¬r.Observable := fun hob => hn (ho r hr hob)
  rcases hu r hr hno with ha | ⟨j, d, hd, hb, hj⟩
  · exact absurd ha hn
  · exact ⟨hno, d, hd, hb, j, hj⟩

/-- 観測できない理由をどの検査設計も添えていない要件は、検査項目がどれも成果物で満たされれば成り立つ。 -/
theorem Artifact.holds_of_no_reason {a : Artifact} (ho : a.ObservableAssured) (hu : a.UnobservableJustified)
    (hm : ∀ d ∈ a.spec.testDesigns, ∀ i ∈ d.items, i.Matches a)
    {r : Requirement} (hr : r ∈ a.spec.requirements) (hn : ∀ d ∈ a.spec.testDesigns, d.unobservable r = none) :
    r.Holds a := by
  refine Classical.byContradiction fun hh => ?_
  have hna : ¬r.Assured a := fun ha => hh (ha.holds hm)
  obtain ⟨_, d, hd, _, j, hj⟩ := Artifact.unassured_unobservable ho hu hr hna
  rw [hn d hd] at hj
  cases hj

/-! ## 検算 -/

/-- 検算。観測できる要件の、断面にある出どころの振る舞いを、検査設計が理由を添えてすべて省くと、設計は仕様を覆っても（`TestDesign.Covers`）、
観測できない理由を添えても、観測できる要件は確かめられず、通らない。 -/
example (a : Artifact) (r : Requirement) (b : Behavior) (x : b.guard.Case) (j j' : Justification)
    (hreq : a.spec.requirements = [r]) (hbasis : r.basis = [.behavior b]) (hb : b ∈ a.spec.behaviors)
    (ho : r.Observable)
    (htd : a.spec.testDesigns = [TestDesign.mk (.behavior b) [] (fun _ => some j) (fun _ => none) (fun _ => none) (fun _ => some j')]) :
    (TestDesign.mk (.behavior b) [] (fun _ => some j) (fun _ => none) (fun _ => none) (fun _ => some j')).Covers ∧
      ¬a.ObservableAssured := by
  refine ⟨fun _ => .inr ⟨j, rfl⟩, fun h => ?_⟩
  obtain ⟨d, hd, _, hc⟩ := h.grounds_covered (by simp [hreq]) ho (β := .behavior b) (by simp [hbasis]) hb
  rw [htd, List.mem_singleton] at hd
  subst hd
  obtain ⟨_, hi, _⟩ := hc x
  exact List.not_mem_nil hi

/-- 検算。観測できない要件は、断面にある出どころの振る舞いの検査設計に観測できない理由を添えれば、覆う項目がなくても通る。 -/
example (a : Artifact) (r : Requirement) (b : Behavior) (j j' : Justification)
    (hreq : a.spec.requirements = [r]) (hbasis : r.basis = [.behavior b]) (hb : b ∈ a.spec.behaviors)
    (htd : a.spec.testDesigns = [TestDesign.mk (.behavior b) [] (fun _ => some j) (fun _ => none) (fun _ => none) (fun _ => some j')]) :
    a.UnobservableJustified := by
  intro r' hr' _
  rw [hreq, List.mem_singleton] at hr'
  subst hr'
  exact .inr ⟨j', TestDesign.mk (.behavior b) [] (fun _ => some j) (fun _ => none) (fun _ => none) (fun _ => some j'),
    by simp [htd], ⟨.behavior b, by simp [hbasis], hb, rfl⟩, rfl⟩

/-- 検算。観測できず確かめられない要件で、出どころの振る舞いが断面から消えたら、その設計に理由が残っていても通らない。 -/
example (a : Artifact) (r : Requirement) (b : Behavior) (hr : r ∈ a.spec.requirements)
    (ho : ¬r.Observable) (hn : ¬r.Assured a) (hbasis : r.basis = [.behavior b]) (hb : b ∉ a.spec.behaviors) :
    ¬a.UnobservableJustified := by
  intro h
  rcases h r hr ho with ha | ⟨_, _, _, ⟨β, hβ, hw, _⟩, _⟩
  · exact hn ha
  · rw [hbasis, List.mem_singleton] at hβ
    subst β
    exact hb hw

end Knowledge.Development
