import Knowledge.Development.PullRequest.Approver
import Knowledge.Documentation.Theorems

/-! # ROI のモデル

承認の費用（`PullRequest.approvalCost`）は、承認者が PR の文書を読む費用。ROI は、リポジトリの費用の減りを、
承認の費用で割ったもの。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- ROI。分子は、PRの価値 1 と、見積もりより減った費用の `reads` 回分の和。分母は承認の費用。
価値を 1 に固定するのは、動かせると差の項を好きなだけ希薄にできるため。 -/
noncomputable def PullRequest.roi (c : CognitiveCost) (reads : Nat) (R : Reader) (d : Document) (p : PullRequest) : Rat :=
  let resultCost := p.result.ruleImplementationCost c
  ((1 : Int) + reads * ((p.body.estimate : Int) - resultCost) : Int) / (PullRequest.approvalCost R d : Rat)

/-- 節が一つでもある文書は、承認の費用が正である。 -/
theorem PullRequest.approvalCost_pos (R : Reader) {d : Document} (h : d.sections ≠ []) :
    0 < PullRequest.approvalCost R d :=
  R.totalCost_pos h

/-- 見積もりを超えないPRは、ROIが正になる。 -/
theorem PullRequest.roi_pos (c : CognitiveCost) (reads : Nat) (R : Reader) {d : Document} (p : PullRequest)
    (h : ¬p.OverEstimate c) (hd : d.sections ≠ []) : 0 < p.roi c reads R d := by
  have hle : p.result.ruleImplementationCost c ≤ p.body.estimate := Nat.not_lt.mp h
  have hnum : (0 : Int) < 1 + reads * ((p.body.estimate : Int) - p.result.ruleImplementationCost c) := by
    have : (0 : Int) ≤ (p.body.estimate : Int) - p.result.ruleImplementationCost c := by omega
    have := Int.mul_nonneg (Int.natCast_nonneg reads) this
    omega
  have hden : (0 : Rat) < (PullRequest.approvalCost R d : Rat) := by
    exact_mod_cast PullRequest.approvalCost_pos R hd
  simp only [PullRequest.roi]
  rw [Rat.lt_div_iff hden, Rat.zero_mul]
  exact_mod_cast hnum

end Knowledge.Development
