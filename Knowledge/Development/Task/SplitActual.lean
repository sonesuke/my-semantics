import Knowledge.Development.Task.Resplit

/-! # 割り方の見込みと実績 -/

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

/-- 割り直しを重ねても、割り直しである。親の作業と健全さは同じ相手のまま、済んだ子は残り続け、辞書式に悪くならないため。 -/
theorem Task.Plan.Resplit.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j k : Task.Plan} (hij : i.Resplit c automated upper a merged j)
    (hjk : j.Resplit c automated upper a merged k) : i.Resplit c automated upper a merged k :=
  ⟨⟨hjk.1.1.trans hij.1.1, hjk.1.2⟩, fun p hp hd => hjk.2.1 p (hij.2.1 p hp hd) hd, hjk.2.2.trans hij.2.2⟩

/-- 健全な割り方には、どの割り直しより辞書式に悪くない割り直しがある。外の巻き込み、中の巻き込み、割り方の費用の順に、
最小のものを選べばよい。見込みが外れたときに求める割り直し（`ProjectManager.Norm.reconsidered`）が、
いつも手当てで満たせることの裏づけになる。 -/
theorem Task.Plan.exists_resplit_best (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    ∃ j, i.Resplit c automated upper a merged j ∧
      ∀ k, j.Resplit c automated upper a merged k → j.SplitNoWorse c automated upper a k := by
  have hi : i.Resplit c automated upper a merged i :=
    ⟨Task.Plan.splitRival_self h, fun _ hp _ => hp, Task.Plan.SplitNoWorse.refl c automated upper a i⟩
  obtain ⟨_, ⟨j1, hj1, rfl⟩, ho⟩ := exists_least
    (P := fun n => ∃ j, i.Resplit c automated upper a merged j ∧ j.outerReach a = n) ⟨_, i, hi, rfl⟩
  obtain ⟨_, ⟨j2, ⟨hj2, hj2o⟩, rfl⟩, hn⟩ := exists_least
    (P := fun n => ∃ j, (i.Resplit c automated upper a merged j ∧ j.outerReach a = j1.outerReach a) ∧
      j.innerReach = n) ⟨_, j1, ⟨hj1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, ⟨⟨hj, hjo⟩, hjn⟩, rfl⟩, hm⟩ := exists_least
    (P := fun m => ∃ j, ((i.Resplit c automated upper a merged j ∧ j.outerReach a = j1.outerReach a) ∧
      j.innerReach = j2.innerReach) ∧ j.splitCost c automated upper a = m) ⟨_, j2, ⟨⟨hj2, hj2o⟩, rfl⟩, rfl⟩
  refine ⟨j, hj, fun k hk => ?_⟩
  have hik := hj.trans hk
  have h1 := hk.outerReach_le
  have h2 := ho _ ⟨k, hik, rfl⟩
  have hko : k.outerReach a = j1.outerReach a := by omega
  have h3 := hk.innerReach_le (by omega)
  have h4 := hn _ ⟨k, ⟨hik, hko⟩, rfl⟩
  have hkn : k.innerReach = j2.innerReach := by omega
  have h5 := hm _ ⟨k, ⟨⟨hik, hko⟩, hkn⟩, rfl⟩
  exact ⟨by show j.outerReach a ≤ k.outerReach a; omega,
    fun _ => ⟨by show j.innerReach ≤ k.innerReach; omega, fun _ => h5⟩⟩

/-- 健全な割り方には、それより費用が真に小さくなる割り直しを持たない割り直しがある。辞書式に最小の割り直しを選べばよい。
その割り直しをさらに割り直しても、外と中の巻き込みは同じままで、費用は小さくならないため。 -/
theorem Task.Plan.exists_resplit_least (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    ∃ j, i.Resplit c automated upper a merged j ∧
      ¬∃ k, j.Resplit c automated upper a merged k ∧
        k.splitCost c automated upper a < j.splitCost c automated upper a := by
  obtain ⟨j, hj, hb⟩ := Task.Plan.exists_resplit_best c automated upper h
  refine ⟨j, hj, fun ⟨k, hk, hlt⟩ => ?_⟩
  have h1 := hb k hk
  have ho : k.outerReach a = j.outerReach a := Nat.le_antisymm hk.outerReach_le h1.1
  have hn : k.innerReach = j.innerReach := Nat.le_antisymm (hk.innerReach_le ho) (h1.2 ho).1
  have := (h1.2 ho).2 hn
  simp only [NoWorse] at this
  omega

end Knowledge.Development
