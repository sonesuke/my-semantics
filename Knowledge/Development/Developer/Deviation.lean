import Knowledge.Development.Developer.Model
import Knowledge.Development.PullRequest.Model

/-! # 逸脱のモデル

PRの理由は、既定路線との差を正当化する。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

/-- 既定路線。作った時点の成果物にIssueの変更要件をそのまま当て、ソースが最小である成果物 `b`。 -/
def PullRequest.DefaultMinimalSource (c : Developer) (p : PullRequest) (b : Artifact) :
    Prop :=
  b.requirements = p.issue.changeRequest.requirements p.base.requirements ∧
    b.behaviors = p.issue.changeRequest.behaviors p.base.behaviors ∧
    b.rules = p.issue.changeRequest.rules p.base.rules ∧
    b.MinimalSource c

/-- 見積もりが正確。既定路線の成果物があり、その費用が見積もりと一致する。承認では、これを判断する。 -/
def PullRequest.EstimateAccurate (c : Developer) (p : PullRequest) : Prop :=
  ∃ b, p.DefaultMinimalSource c b ∧ b.ruleSourceCost c = p.body.estimate

/-- 見積もりを超える。結果のルールとソースの費用が、既定路線の見積もりより大きい。 -/
def PullRequest.OverEstimate (c : Developer) (p : PullRequest) : Prop :=
  p.body.estimate < p.result.ruleSourceCost c

/-- 範囲を変えた理由。変えていなければない。 -/
def PullRequest.Scope.justifications : PullRequest.Scope → List Justification
  | .asIssued => []
  | .rescoped _ j => [j]

/-- 見積もりが正確で見積もりを超えないPRは、既定路線より費用が大きくならない。
範囲を変えていれば、既定路線より小さくなることもある。 -/
theorem PullRequest.cost_le_default (c : Developer) (p : PullRequest)
    (hacc : p.EstimateAccurate c) (hover : ¬p.OverEstimate c) :
    ∀ b, p.DefaultMinimalSource c b →
      p.result.ruleSourceCost c ≤ b.ruleSourceCost c := by
  intro b hb
  obtain ⟨b', hb', heq⟩ := hacc
  obtain ⟨hr, hbe, hru, hm⟩ := hb
  obtain ⟨hr', hbe', hru', hm'⟩ := hb'
  have hrules : b'.rules = b.rules := hru'.trans hru.symm
  have hsrc : Source.cost c b'.rules b'.sources ≤
      Source.cost c b.rules b.sources :=
    hm'.2.2 b (hr.trans hr'.symm) (hbe.trans hbe'.symm) (hru.trans hru'.symm) hm.1 hm.2.1
  have hle : b'.ruleSourceCost c ≤ b.ruleSourceCost c := by
    simp only [Artifact.ruleSourceCost]
    rw [hrules] at hsrc ⊢
    exact Nat.add_le_add_left hsrc _
  calc p.result.ruleSourceCost c ≤ p.body.estimate := Nat.not_lt.mp hover
    _ = b'.ruleSourceCost c := heq.symm
    _ ≤ b.ruleSourceCost c := hle

open Classical in
/-- 逸脱。既定路線との差のうち、承認で理由を読まなければならないもの。 -/
noncomputable def PullRequest.deviations (c : Developer) (p : PullRequest) : List Justification :=
  p.body.scope.justifications ++
    p.body.verification.uncovered ++
    (if p.OverEstimate c then [p.body.implementationJustification] else []) ++
    p.body.branchDeviations.map (·.2) ++
    p.body.copyDeviations.map (·.2)

/-- PR が理由つきの写しを入れれば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem PullRequest.deviations_ne_nil_of_copy (c : Developer) (p : PullRequest) {d : PullRequest.CopyDeviation}
    (hd : d.Introduced p.base p.result) : p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := p.body.copies d hd
  have hm : j ∈ p.deviations c := by
    simp only [PullRequest.deviations, List.mem_append, List.mem_map]
    exact .inr ⟨(d, j), hj, rfl⟩
  rw [he] at hm
  cases hm

end Knowledge.Development
