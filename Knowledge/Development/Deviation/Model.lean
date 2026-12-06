import Knowledge.Development.Developer.Model

/-! # 既定路線と逸脱

変更の理由は、既定路線との差を正当化する。既定路線と逸脱は、PR に限らず、変更一般についての考え方なので、
PR ではなく、抽象の変更（`Change`）の上で定める。PR は、自分を変更として見て（`PullRequest.change`）、これを使う。
依存は、逸脱から PR へではなく、PR から逸脱への一方向になる。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits NoWorse NoWorseThan)

open Knowledge.InformationArchitecture (Map)

/-- 変更。作った時点の成果物に、変更要件を当てて変更後の成果物にするもの。既定路線を決めるもの（当てる変更要件と区域）と、
既定路線の費用の見積もりと、見積もりを超えてよい理由を持つ。PR は、変更の一つである。 -/
structure Change where
  base : Artifact                     -- 作った時点の成果物
  result : Artifact                   -- 変更後の成果物
  request : Artifact.ChangeRequest    -- 既定路線で当てる変更要件
  zone : Map.Zone                     -- 区域（触れてよい場所）
  estimate : Nat                      -- 既定路線の費用の見積もり
  overrun : Justification             -- 費用が見積もりを超えてよい理由

/-- 既定路線。作った時点の成果物に変更要件をそのまま当て、区域の外は作った時点のままで、
区域の中でソースが最小である成果物 `b`。区域の外の汚れ（前からあるデッドコードなど）は、既定路線でも残る。 -/
def Change.DefaultMinimalSource (c : Developer) (ch : Change) (b : Artifact) : Prop :=
  b.requirements = ch.request.requirements ch.base.requirements ∧
    b.behaviors = ch.request.behaviors ch.base.behaviors ∧
    b.rules = ch.request.rules ch.base.rules ∧
    b.MinimalSource c ch.zone ch.base

/-- 見積もりが正確。既定路線の成果物があり、その費用が見積もりと一致する。承認では、これを判断する。 -/
def Change.EstimateAccurate (c : Developer) (ch : Change) : Prop :=
  ∃ b, ch.DefaultMinimalSource c b ∧ b.ruleSourceCost c = ch.estimate

/-- 見積もりを超える。変更後のルールとソースの費用が、既定路線の見積もりより大きい（基準と比べる程度を満たさない）。 -/
def Change.OverEstimate (c : Developer) (ch : Change) : Prop :=
  ¬NoWorseThan (Artifact.ruleSourceCost c) ch.estimate ch.result

/-- 見積もりとの比較は、逸脱の段にある。見積もりに収まるか、超えてよい理由を持つ。
変更は超えてよい理由をいつも持つので、どの変更もこの規則を通り、理由を読むかは見積もりを超えたかで決まる。 -/
theorem Change.admits_estimate (c : Developer) (ch : Change) :
    Admits (NoWorseThan (Artifact.ruleSourceCost c) ch.estimate ch.result) (· = ch.overrun) :=
  .inr ⟨_, rfl⟩

/-- 見積もりが正確で見積もりを超えない変更は、既定路線より費用が大きくならない（程度）。
既定路線と違う変更要件を当てていれば、既定路線より小さくなることもある。 -/
theorem Change.cost_le_default (c : Developer) (ch : Change)
    (hacc : ch.EstimateAccurate c) (hover : ¬ch.OverEstimate c) :
    ∀ b, ch.DefaultMinimalSource c b → NoWorse (Artifact.ruleSourceCost c) ch.result b := by
  intro b hb
  show ch.result.ruleSourceCost c ≤ b.ruleSourceCost c
  obtain ⟨b', hb', heq⟩ := hacc
  obtain ⟨hr, hbe, hru, hm⟩ := hb
  obtain ⟨hr', hbe', hru', hm'⟩ := hb'
  have hrules : b'.rules = b.rules := hru'.trans hru.symm
  have hsrc : Source.cost c b'.rules b'.sources ≤
      Source.cost c b.rules b.sources :=
    hm'.2.2.2 b (hr.trans hr'.symm) (hbe.trans hbe'.symm) (hru.trans hru'.symm) hm.1 hm.2.1 hm.2.2.1
  have hle : b'.ruleSourceCost c ≤ b.ruleSourceCost c := by
    simp only [Artifact.ruleSourceCost]
    rw [hrules] at hsrc ⊢
    exact Nat.add_le_add_left hsrc _
  calc ch.result.ruleSourceCost c ≤ ch.estimate := Classical.not_not.mp hover
    _ = b'.ruleSourceCost c := heq.symm
    _ ≤ b.ruleSourceCost c := hle

/-- 既定路線では、区域の外のソースは作った時点と同じ。そのため、既定路線をたどる変更は、区域の外の費用を変えない。
区域の外の費用を下げられるのは、区域の外まで区域に入れた変更（リファクタリング）だけである。 -/
theorem Change.outsideSources_eq_of_default {c : Developer} {ch : Change} {b : Artifact}
    (h : ch.DefaultMinimalSource c b) : b.outsideSources ch.zone = ch.base.outsideSources ch.zone :=
  (Artifact.SameOutside.outsideSources_eq h.2.2.2.2.2.1).symm

/-- 作った時点の成果物の要件・振る舞い・ルールが同じで、区域の外で一致する二つの変更は、変更要件と区域が同じなら、既定路線が同じである。 -/
theorem Change.defaultMinimalSource_iff_of_sameOutside {c : Developer} {ch ch' : Change}
    (hr : ch'.request = ch.request) (hz : ch'.zone = ch.zone)
    (hq : ch'.base.requirements = ch.base.requirements)
    (hv : ch'.base.behaviors = ch.base.behaviors) (hu : ch'.base.rules = ch.base.rules)
    (ho : Artifact.SameOutside ch.zone ch.base ch'.base) (b : Artifact) :
    ch.DefaultMinimalSource c b ↔ ch'.DefaultMinimalSource c b := by
  have ho' : Artifact.SameOutside ch.zone ch'.base ch.base := Map.Zone.SameOutside.symm ho
  have hs : ∀ x, Artifact.SameOutside ch.zone ch.base x ↔ Artifact.SameOutside ch.zone ch'.base x :=
    fun x => ⟨fun h => Map.Zone.SameOutside.trans ho' h, fun h => Map.Zone.SameOutside.trans ho h⟩
  simp only [Change.DefaultMinimalSource, Artifact.MinimalSource, hr, hz, hq, hv, hu, hs]

end Knowledge.Development
