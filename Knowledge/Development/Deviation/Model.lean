import Knowledge.Development.Developer.Model
import Knowledge.Development.PullRequest.Model

/-! # 逸脱のモデル

PRの理由は、既定路線との差を正当化する。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits NoWorse NoWorseThan)

/-- 既定路線。作った時点の成果物にIssueの変更要件をそのまま当て、Issue の区域の外は作った時点のままで、
区域の中でソースが最小である成果物 `b`。区域の外の汚れ（前からあるデッドコードなど）は、既定路線でも残る。 -/
def PullRequest.DefaultMinimalSource (c : Developer) (p : PullRequest) (b : Artifact) :
    Prop :=
  b.requirements = p.issue.changeRequest.requirements p.base.requirements ∧
    b.behaviors = p.issue.changeRequest.behaviors p.base.behaviors ∧
    b.rules = p.issue.changeRequest.rules p.base.rules ∧
    b.MinimalSource c p.issue.zone p.base

/-- 見積もりが正確。既定路線の成果物があり、その費用が見積もりと一致する。承認では、これを判断する。 -/
def PullRequest.EstimateAccurate (c : Developer) (p : PullRequest) : Prop :=
  ∃ b, p.DefaultMinimalSource c b ∧ b.ruleSourceCost c = p.body.estimate

/-- 見積もりを超える。結果のルールとソースの費用が、既定路線の見積もりより大きい（基準と比べる程度を満たさない）。 -/
def PullRequest.OverEstimate (c : Developer) (p : PullRequest) : Prop :=
  ¬NoWorseThan (Artifact.ruleSourceCost c) p.body.estimate p.result

/-- 見積もりとの比較は、逸脱の段にある。見積もりに収まるか、超えてよい理由を持つ。
本文が超えてよい理由をいつも持つので、どのPRもこの規則を通り、理由を読むかは見積もりを超えたかで決まる（`PullRequest.deviations`）。 -/
theorem PullRequest.admits_estimate (c : Developer) (p : PullRequest) :
    Admits (NoWorseThan (Artifact.ruleSourceCost c) p.body.estimate p.result) (· = p.body.implementationJustification) :=
  .inr ⟨_, rfl⟩

/-- 見積もりが正確で見積もりを超えないPRは、既定路線より費用が大きくならない（程度）。
範囲を変えていれば、既定路線より小さくなることもある。 -/
theorem PullRequest.cost_le_default (c : Developer) (p : PullRequest)
    (hacc : p.EstimateAccurate c) (hover : ¬p.OverEstimate c) :
    ∀ b, p.DefaultMinimalSource c b → NoWorse (Artifact.ruleSourceCost c) p.result b := by
  intro b hb
  show p.result.ruleSourceCost c ≤ b.ruleSourceCost c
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
  calc p.result.ruleSourceCost c ≤ p.body.estimate := Classical.not_not.mp hover
    _ = b'.ruleSourceCost c := heq.symm
    _ ≤ b.ruleSourceCost c := hle

open Classical in
/-- 逸脱。既定路線との差のうち、承認で理由を読まなければならないもの。逸脱の段の規則（範囲・検証・見積もり・ブランチ・写し・区域）の、
満たさなかった規則に添えた理由の集まり。 -/
noncomputable def PullRequest.deviations (c : Developer) (p : PullRequest) : List Justification :=
  p.body.scope.justification.toList ++
    p.body.verification.uncovered ++
    (if p.OverEstimate c then [p.body.implementationJustification] else []) ++
    p.body.branchDeviations.map (·.2) ++
    p.body.copyDeviations.map (·.2) ++
    p.body.zoneJustification.toList

/-- PR が理由つきの写しを入れれば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem PullRequest.deviations_ne_nil_of_copy (c : Developer) (p : PullRequest) {d : PullRequest.CopyDeviation}
    (hd : d.Introduced p.base p.result) : p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := (p.body.copies d).resolve_left (Classical.not_not.mpr hd)
  have hm : j ∈ p.deviations c := by
    simp only [PullRequest.deviations, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(d, j), hj, rfl⟩)
  rw [he] at hm
  cases hm

/-- PR が区域の外に触れれば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem PullRequest.deviations_ne_nil_of_outOfZone (c : Developer) (p : PullRequest) (h : p.OutOfZone) :
    p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := PullRequest.zoneJustification_of_outOfZone h
  have hm : j ∈ p.deviations c := by
    simp [PullRequest.deviations, hj]
  rw [he] at hm
  cases hm

end Knowledge.Development
