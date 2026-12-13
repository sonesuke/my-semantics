import Knowledge.Development.Task.SplitCost

/-! # 割り方の巻き込み

割り方が巻き込むもの（外の巻き込み・中の巻き込み）を、割る時点の断面から見込む。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 取り返しのつかなさ

間違えたときに戻すのが高いもの、戻せないものは、人が払う費用より優先する。人が払う費用をどれだけ下げても、
取り返しのつかなさが増える埋め合わせにはならない。取り返しのつかなさには、二つある。
- 外の巻き込み：外から見える振る舞いの変化に巻き込む人の数。届く環境（開発環境か本番か）で、巻き込む人の数が違う（`Task.Plan.outerReach`）。
- 中の巻き込み：その子の上に積まれる子。待つ子が多いほど、間違えたときにやり直す子が増える（戻すのが高い）。
重みをつけて足すと、人が払う費用で取り返しのつかなさを埋め合わせられてしまうので、足さずに、外の巻き込み、中の巻き込み、
人が払う費用の順に比べる（辞書式）。どれも割り方の費用と同じく、割る時点の断面から見込む。 -/

open Classical in
/-- 仕様に加える振る舞いが外から見えれば、外を巻き込む。加える振る舞いは、外から見える振る舞いの変化（加える・変える）の後の側になるため。 -/
theorem Task.outerReach_pos_of_exposed {t : Task} {a : Artifact} {b : Behavior} (hb : b ∈ t.addedBehaviors a)
    (he : b.Exposed) : 0 < t.outerReach a := by
  unfold Task.outerReach Task.exposedChanges Behavior.changes
  refine List.length_pos_of_mem (a := match (a.spec.behaviors.filter fun o => decide (o ∉ (t.changeRequest.applySpec a.spec).behaviors)).find?
      (fun o => decide (o.name = b.name)) with
    | some o => .modify o b
    | none => .add b) (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩), ?_⟩)
  split <;> simp [Behavior.Change.Exposed, he]

/-- 外を巻き込まず、自動の証拠が、仕様に加える振る舞いのどの組み合わせも含めば、人が確かめる費用は 0 である。
外を巻き込まなければ、仕様に加える振る舞いはどれも外から見えないため（`Task.outerReach_pos_of_exposed`）。 -/
theorem Task.checkCost_eq_zero_of_covers (c : Developer) {automated : List Evidence} {a : Artifact} {t : Task}
    (ho : t.outerReach a = 0) (h : ∀ b ∈ t.addedBehaviors a, ∀ x, Evidence.Covers automated b x) :
    t.checkCost c automated a = 0 := by
  unfold Task.checkCost
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  have hne : ¬b.Exposed := fun he => by have := Task.outerReach_pos_of_exposed hb he; omega
  rw [List.filter_eq_nil_iff.mpr (by simpa [hne] using fun x _ => h b hb x)]
  rfl

open Classical in
/-- 自動の証拠をどれだけ足しても、人が確かめる費用は、外から見える振る舞いを人が確かめる費用より小さくならない。 -/
theorem Task.exposedCheckCost_le_checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) :
    t.exposedCheckCost c a ≤ t.checkCost c automated a := by
  unfold Task.exposedCheckCost Task.checkCost
  induction t.addedBehaviors a with
  | nil => simp
  | cons b l ih =>
    by_cases he : b.Exposed
    · have hf : b.cases.filter (fun x => decide (b.Exposed ∨ ¬Evidence.Covers automated b x)) =
          b.cases := List.filter_eq_self.mpr fun x _ => by simp [he]
      simp only [List.map_cons, List.sum_cons, hf]
      simp only [List.filter_cons, he, decide_true, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, he, decide_false, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- 環境。変化が届く先と、そこで巻き込む人の数。 -/
structure Environment where
  people : Nat   -- 巻き込む人の数
  deriving Inhabited

/-- 開発環境。子のブランチと親のブランチで、自由にデプロイしてよい。巻き込むのは開発者。 -/
opaque Environment.development : Environment

/-- 本番。親のブランチを幹に届けたとき（本番へのデプロイ）に変化が届く。巻き込むのは利用者。 -/
opaque Environment.production : Environment

/-- 割り方の外の巻き込み（見込み）。子の変化は開発環境に、根（親の PR）の変化は本番に届く。
それぞれ、外から見える振る舞いの変化の数に、届く環境で巻き込む人の数を掛けて足す。 -/
noncomputable def Task.Plan.outerReach (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.task.outerReach a)).sum * Environment.development.people +
    i.task.outerReach a * Environment.production.people

open Classical in
/-- 子 `p` を待つ子。`p` の後に来る（`Task.Plan.Ordered`）子。直接待つ子だけでなく、それを待つ子も `p` の上に積まれる。 -/
noncomputable def Task.Plan.waiters (i p : Task.Plan) : List Task.Plan :=
  i.children.filter fun q => decide (i.Ordered p q)

/-- 子 `p` の中の巻き込み（見込み）。`p` を推移的に待つ子の数。 -/
noncomputable def Task.Plan.waiterCount (i p : Task.Plan) : Nat :=
  (i.waiters p).length

/-- 割り方の中の巻き込み（見込み）。子ごとの中の巻き込みの和。 -/
noncomputable def Task.Plan.innerReach (i : Task.Plan) : Nat :=
  (i.children.map i.waiterCount).sum

/-! ## 巻き込みを減らす切り方 -/

/-- 子もそれぞれ本番に届けたときの外の巻き込み。子の変化も、根の変化も、本番で巻き込む人の数を掛けて足す。 -/
noncomputable def Task.Plan.directOuterReach (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.task.outerReach a)).sum * Environment.production.people +
    i.task.outerReach a * Environment.production.people

/-- 外の巻き込みを減らす指針。外から見える変化は、開発環境（子と親のブランチ）で組み上げ、本番には根（親の PR）だけが届ける。
開発環境で巻き込む人が本番より多くなければ、子をそれぞれ本番に届けるより、外の巻き込みは大きくならない。 -/
theorem Task.Plan.outerReach_le_direct (a : Artifact) (i : Task.Plan)
    (h : Environment.development.people ≤ Environment.production.people) :
    i.outerReach a ≤ i.directOuterReach a := by
  unfold Task.Plan.outerReach Task.Plan.directOuterReach
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

/-- 中の巻き込みを減らす指針。子が待つのは、要るときだけにする。子が待つリファクタリングは、その子の作業領域にエントロピーがあるときだけ。
要らない待ちは、子の上に積まれる子を増やす。 -/
def Task.Plan.WaitsNecessary (c : Developer) (a : Artifact) (i : Task.Plan) : Prop :=
  ∀ q ∈ i.children, ∀ w ∈ q.waitsFor, w.task.Refactoring ∧ 0 < a.entropy c q.task.workArea

end Knowledge.Development
