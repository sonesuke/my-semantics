import Knowledge.Development.Task.Model
import Knowledge.Development.Developer.Model

/-! # 割り方のモデル

Issue の割り方（計画の子の分け方）は、子の PR で人が払う認知負荷を決める。割り方が下手だと、子の PR に逸脱が増え、
人が確かめる検証の費用が重なる。そこで、割り方の費用を、子ごとの、人が確かめる費用と逸脱の費用の和とする。
割り方を比べるには、子の PR が出る前に測れなければならないので、どちらも割る時点の断面から見込む。

二つの費用は、逆を向くことがある。一つの操作をレイヤーで割ると、子は区域に沿うので区域の外に触れにくいが、
子の要件は内部の言葉になり、既定の形から外れる（`Task.GoodForm`）。操作そのものは、それを仕様に加える子でしか確かめられない。
操作の単位で割ると、その逆になる。どちらか一方だけを数えると、割り方を見誤る。

割り方が正しいか（`Task.Plan.HealthyAt`）は条件の段で問う。費用は、割り方がうまいかを比べるための程度である。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)

/-! ## 人が確かめる費用 -/

/-- 自動の証拠が含む。自動で確かめられる証拠 `automated`（CI のテストなど）が、振る舞い `b` の操作を状態 `c` を引数にして動かし、
期待値と照合する。どの証拠が何を含むかは、人が判定する。 -/
opaque Evidence.Covers : List Evidence → (b : Behavior) → Factor.Case b.factors → Prop

open Classical in
/-- 仕様に加える振る舞い。変更要件を断面 `a` の仕様に当てた振る舞いのうち、`a` にないもの。 -/
noncomputable def Task.addedBehaviors (t : Task) (a : Artifact) : List Behavior :=
  (t.changeRequest.applySpec a.spec).behaviors.filter fun b => decide (b ∉ a.behaviors)

open Classical in
/-- 人が確かめる費用（見込み）。仕様に加える振る舞いの組み合わせのうち、自動の証拠が含まないものを、人が確かめる費用の和。
自動の証拠が含む組み合わせは、何度確かめても人の負荷にならないので数えない。 -/
noncomputable def Task.checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) : Nat :=
  ((t.addedBehaviors a).map fun b =>
    (((Factor.cases b.factors).filter fun x => decide ¬Evidence.Covers automated b x).map (c.check b)).sum).sum

/-- 自動の証拠が、仕様に加える振る舞いのどの組み合わせも含めば、人が確かめる費用は 0 である。 -/
theorem Task.checkCost_eq_zero_of_covers (c : Developer) {automated : List Evidence} {a : Artifact} {t : Task}
    (h : ∀ b ∈ t.addedBehaviors a, ∀ x, Evidence.Covers automated b x) : t.checkCost c automated a = 0 := by
  unfold Task.checkCost
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  rw [List.filter_eq_nil_iff.mpr (by simpa using fun x _ => h b hb x)]
  rfl

/-- リファクタリングは、仕様に振る舞いを加えない。仕様を変えないため。 -/
theorem Task.addedBehaviors_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.addedBehaviors a = [] := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  simp [Task.addedBehaviors, hj, Artifact.ChangeRequest.applySpec_keep, Artifact.spec]

/-- リファクタリングの子は、人が確かめる費用が 0 である。振る舞いを加えないので、加えた振る舞いを人が確かめることがない。 -/
theorem Task.checkCost_of_refactoring (c : Developer) (automated : List Evidence) {t : Task} (h : t.Refactoring)
    (a : Artifact) : t.checkCost c automated a = 0 := by
  simp [Task.checkCost, Task.addedBehaviors_of_refactoring h a]

/-! ## 逸脱の費用

割る時点の断面から見込める逸脱を数える。写しを入れるかは実装を書くまで分からないので、見込まない。 -/

/-- 区域の外に触れる見込み。区域の外を断面 `a` のままにして、変更後の仕様を、正しく、設計ルールに適合して実現する成果物がない。
区域の中だけでは作れないので、子の PR は区域の外に触れる理由を持つことになる。 -/
def Task.ForcedOutOfZone (a : Artifact) (t : Task) : Prop :=
  ¬∃ b : Artifact, b.spec = t.changeRequest.applySpec a.spec ∧ b.Correct ∧ b.Conforms ∧ Artifact.SameOutside t.zone a b

/-- 正しく、設計ルールに適合する断面では、リファクタリングは区域の外に触れずに済む。断面そのものが、変更後の仕様を実現するため。 -/
theorem Task.not_forcedOutOfZone_of_refactoring {a : Artifact} {t : Task} (h : t.Refactoring)
    (hc : a.Correct) (hf : a.Conforms) : ¬t.ForcedOutOfZone a := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact fun hn => hn ⟨a, by rw [hj, Artifact.ChangeRequest.applySpec_keep], hc, hf, Map.Zone.SameOutside.refl _ a.map⟩

/-- 見積もりを超える見込み。変更の作業の区域に、断面 `a` でエントロピーがあり、先にリファクタリングを待たない。
乱れた区域では、既定路線の費用を見積もっても、超える理由を書くことになる。 -/
def Task.Plan.OverrunExpected (c : Developer) (a : Artifact) (p : Task.Plan) : Prop :=
  ¬p.task.Refactoring ∧ 0 < a.entropy c p.task.zone ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring

/-- 先にリファクタリングを待つ子は、見積もりを超える見込みがない。 -/
theorem Task.Plan.not_overrunExpected_of_waits (c : Developer) (a : Artifact) {p : Task.Plan}
    (h : ∃ w ∈ p.waitsFor, w.task.Refactoring) : ¬p.OverrunExpected c a :=
  fun hn => hn.2.2 h

/-- 既定の形から外れる見込み。変更の作業が、要求の言葉で書かれ、一通りの実動作確認で確かめられる形（`Task.GoodForm`）でない。
レイヤーで割った子の要件は、内部の言葉になり、外から観測できないので、ここに入る。 -/
def Task.OffForm (upper : DomainModeling.Context) (t : Task) : Prop :=
  ¬t.Refactoring ∧ ¬t.GoodForm upper

open Classical in
/-- 逸脱の費用（見込み）。割る時点で見込める逸脱（区域の外・見積もりの超過・既定の形）ごとに、理由を書いて読む費用がかかる。 -/
noncomputable def Task.Plan.deviationCost (c : Developer) (upper : DomainModeling.Context) (a : Artifact) (p : Task.Plan) : Nat :=
  c.justify * ((if p.task.ForcedOutOfZone a then 1 else 0) + (if p.OverrunExpected c a then 1 else 0) +
    (if p.task.OffForm upper then 1 else 0))

/-- 既定の形から外れる子は、少なくとも理由一つ分の逸脱の費用がかかる。 -/
theorem Task.Plan.justify_le_deviationCost_of_offForm (c : Developer) (a : Artifact) {upper : DomainModeling.Context}
    {p : Task.Plan} (h : p.task.OffForm upper) : c.justify ≤ p.deviationCost c upper a := by
  unfold Task.Plan.deviationCost
  rw [ite_eq_left h]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子は逸脱の費用が 0 である。 -/
theorem Task.Plan.deviationCost_of_refactoring (c : Developer) (upper : DomainModeling.Context) {a : Artifact}
    {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) : p.deviationCost c upper a = 0 := by
  have h1 := Task.not_forcedOutOfZone_of_refactoring h hc hf
  have h2 : ¬p.OverrunExpected c a := fun hn => hn.1 h
  have h3 : ¬p.task.OffForm upper := fun hn => hn.1 h
  simp [Task.Plan.deviationCost, h1, h2, h3]

/-! ## 割り方の費用 -/

/-- 子の費用（見込み）。子が表す作業の、人が確かめる費用と逸脱の費用の和。 -/
noncomputable def Task.Plan.childCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (p : Task.Plan) : Nat :=
  p.task.checkCost c automated a + p.deviationCost c upper a

/-- 割り方の費用（見込み）。計画の子ごとの費用の和。割る時点の断面 `a` から見込むので、子の PR が出る前に、割り方どうしを比べられる。 -/
noncomputable def Task.Plan.splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.childCost c automated upper a)).sum

/-- 子の費用は、割り方の費用に含まれる。 -/
theorem Task.Plan.childCost_le_splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i p : Task.Plan} (hp : p ∈ i.children) :
    p.childCost c automated upper a ≤ i.splitCost c automated upper a :=
  Knowledge.InformationArchitecture.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子の費用は 0 である。振る舞いを加えず、区域の外に触れず、
見積もりの超過も既定の形も問われないため。 -/
theorem Task.Plan.childCost_of_refactoring (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) :
    p.childCost c automated upper a = 0 := by
  simp [Task.Plan.childCost, Task.checkCost_of_refactoring c automated h a, Task.Plan.deviationCost_of_refactoring c upper h hc hf]

end Knowledge.Development
