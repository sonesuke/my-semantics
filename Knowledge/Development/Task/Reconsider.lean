import Knowledge.Development.Task.SplitCost

/-! # 割り方を見直す合図

子の PR が見込みを外れたら、割り方を見直す。いつ止めて割り直すかの基準。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 見込みと実績

割り方の費用は割る時点の見込みで、子の PR で初めて分かることもある。子の PR を、作った時点の断面で見込んだ子の費用と、
逸脱の種類ごとに比べる。費用の単位は種類ごとに違う（理由を書いて読む費用、作業領域を読む費用、人が確かめる費用）ので、足して比べない。
写し・ブランチの逸脱・確かめない理由は、割り方の見込みに入らないので比べない。既定の形から外れるかは Issue の性質で、
PR では変わらないので比べない。 -/

/-- PR が実際に引き受けた作業。Issue の作業の変更要件を、PR が引き受けた変更要件に置き換えたもの。 -/
def PullRequest.undertaken (p : PullRequest) : Task :=
  { p.task with kind := .change p.changeRequest }

/-- 人が確かめた費用（実績）。PR が実際に加えた振る舞いの組み合わせのうち、外から見える振る舞いのものと、PR の CI の証拠が含まないものを、人が確かめる費用の和。
見込み（`Task.checkCost`）と同じ証拠 `p.ci.results` で測るので、見込みとの差は、加えた振る舞いが見込みと違ったかを表す。
割る時点の自動の証拠は、このモデルに残らないので使わない。 -/
noncomputable def PullRequest.checkedCost (c : Developer) (p : PullRequest) : Nat :=
  p.undertaken.checkCost c p.ci.results p.base

/-- 範囲を変えていない PR では、人が確かめた費用は見込みのとおりである。加えた振る舞いは、Issue の変更要件で決まるため。 -/
theorem PullRequest.checkedCost_of_not_rescoped (c : Developer) {p : PullRequest} (h : ¬p.Rescoped) :
    p.checkedCost c = p.task.checkCost c p.ci.results p.base := by
  have he : p.changeRequest = p.issue.changeRequest := Classical.not_not.mp h
  have ht : p.undertaken.changeRequest = p.task.changeRequest := by
    simp [PullRequest.undertaken, Task.changeRequest, he, Issue.changeRequest, PullRequest.task]
  simp [PullRequest.checkedCost, Task.checkCost, Task.addedBehaviors, ht]

/-- 子の PR が見込みを外れた。作った時点の断面で見込まなかった逸脱を持つ。
- 範囲を変えた。割り方は、Issue の変更要件のとおりに作ることを見込むため。人が確かめる費用が見込みと違うのも、ここに入る
  （`PullRequest.unforeseen_of_checkedCost_ne`）。
- 作業領域の外に触れたが、作業領域の外に触れる見込み（`Task.ForcedOutOfWorkArea`）はなかった。
- 見積もりを超えたが、見積もりを超える見込み（`Task.Plan.OverrunExpected`）はなかった。 -/
def PullRequest.Unforeseen (c : Developer) (p : PullRequest) : Prop :=
  p.Rescoped ∨ (p.OutOfWorkArea ∧ ¬p.task.ForcedOutOfWorkArea p.base) ∨
    (p.OverEstimate c ∧ ¬p.issue.taskPlan.OverrunExpected c p.base)

/-- 人が確かめた費用が見込みと違えば、子の PR は見込みを外れた。 -/
theorem PullRequest.unforeseen_of_checkedCost_ne (c : Developer) {p : PullRequest}
    (h : p.checkedCost c ≠ p.task.checkCost c p.ci.results p.base) : p.Unforeseen c :=
  .inl fun hr => h (PullRequest.checkedCost_of_not_rescoped c (Classical.not_not.mpr hr))

end Knowledge.Development
