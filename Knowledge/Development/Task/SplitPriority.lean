import Knowledge.Development.Task.SplitRisk

/-! # 割り方の優先

巻き込みは、人が払う費用に優先する。割り方を、外の巻き込み・中の巻き込み・人が払う費用の順に辞書式に比べ、同じ親の健全な割り方と比べる程度でうまさを測る。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 辞書式の比べ方 -/

/-- 割り方 `j` は `i` より悪くない（辞書式）。外の巻き込みが大きくなく、同じなら中の巻き込みが大きくなく、それも同じなら
人が払う費用（`Task.Plan.splitCost`）が大きくない。段ごとに程度の規則（`NoWorse`）で比べ、前の段が同じときだけ次の段に進む。
重みをつけて足さないので、前の段の差は、後の段のどんな差でも埋め合わせられない。 -/
def Task.Plan.SplitNoWorse (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (j i : Task.Plan) : Prop :=
  NoWorse (Task.Plan.outerReach a) j i ∧
    (i.outerReach a = j.outerReach a → NoWorse Task.Plan.innerReach j i ∧
      (i.innerReach = j.innerReach → NoWorse (Task.Plan.splitCost c automated upper a) j i))

/-- どの割り方も、自分より悪くない。 -/
theorem Task.Plan.SplitNoWorse.refl (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : i.SplitNoWorse c automated upper a i :=
  ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩

/-- 悪くないことは、重ねられる。 -/
theorem Task.Plan.SplitNoWorse.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {i j k : Task.Plan} (hkj : k.SplitNoWorse c automated upper a j)
    (hji : j.SplitNoWorse c automated upper a i) : k.SplitNoWorse c automated upper a i := by
  obtain ⟨hkj1, hkj2⟩ := hkj
  obtain ⟨hji1, hji2⟩ := hji
  simp only [NoWorse] at *
  refine ⟨Nat.le_trans hkj1 hji1, fun hik => ?_⟩
  have hij : i.outerReach a = j.outerReach a := by omega
  have hjk : j.outerReach a = k.outerReach a := by omega
  obtain ⟨hkj3, hkj4⟩ := hkj2 hjk
  obtain ⟨hji3, hji4⟩ := hji2 hij
  refine ⟨Nat.le_trans hkj3 hji3, fun hikn => ?_⟩
  exact Nat.le_trans (hkj4 (by omega)) (hji4 (by omega))

/-! ## 割り方のうまさ

同じ親の、別の健全な割り方と段ごとに比べる程度。外の巻き込みの超過は、相手の中の最小との差。中の巻き込みの超過は、外の巻き込みが最小の相手の中の最小との差。
割り方のエントロピー（人が払う費用の超過）は、外と中の巻き込みが最小の相手の中の最小との差。 -/

/-- 比べる相手の割り方。同じ親の作業（根の `task`、つまり親の要件）を、断面 `a` で健全に割る計画。
待つリファクタリングと子の分け方は、割り方の一部なので、違ってよい。 -/
def Task.Plan.SplitRival (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  j.task = i.task ∧ j.HealthyAt a merged recorded

open Classical in
/-- 計画のうち `P` を満たすものの `f` の最小。満たすものがなければ `d`。 -/
private noncomputable def leastOf (P : Task.Plan → Prop) (f : Task.Plan → Nat) (d : Nat) : Nat :=
  if h : ∃ n, ∃ j, P j ∧ f j = n then Classical.choose (exists_least h) else d

private theorem leastOf_le {P : Task.Plan → Prop} {f : Task.Plan → Nat} {d : Nat} {j : Task.Plan} (hj : P j) :
    leastOf P f d ≤ f j := by
  have h : ∃ n, ∃ j, P j ∧ f j = n := ⟨_, j, hj, rfl⟩
  simp only [leastOf, h, dite_true]
  exact (Classical.choose_spec (exists_least h)).2 _ ⟨j, hj, rfl⟩

private theorem leastOf_attained {P : Task.Plan → Prop} {f : Task.Plan → Nat} {d : Nat} (h : ∃ j, P j) :
    ∃ j, P j ∧ f j = leastOf P f d := by
  obtain ⟨j, hj⟩ := h
  have h' : ∃ n, ∃ j, P j ∧ f j = n := ⟨_, j, hj, rfl⟩
  simp only [leastOf, h', dite_true]
  exact (Classical.choose_spec (exists_least h')).1

/-- 最小の外の巻き込み。比べる相手の外の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastOuterReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  leastOf (fun j => i.SplitRival a merged j recorded) (·.outerReach a) (i.outerReach a)

/-- 外の巻き込みが最小の相手。 -/
def Task.Plan.OuterLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.SplitRival a merged j recorded ∧ j.outerReach a = i.leastOuterReach a merged recorded

/-- 最小の中の巻き込み。外の巻き込みが最小の相手の中の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastInnerReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  leastOf (fun j => i.OuterLeast a merged j recorded) Task.Plan.innerReach i.innerReach

/-- 外と中の巻き込みが最小の相手。 -/
def Task.Plan.InnerLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.OuterLeast a merged j recorded ∧ j.innerReach = i.leastInnerReach a merged recorded

/-- 最小の割り方の費用。外と中の巻き込みが最小の相手の、割り方の費用のうち、最小のもの。相手がなければ、今の費用とする。
取り返しのつかなさが最小でない相手の費用は、どれだけ小さくても比べない。 -/
noncomputable def Task.Plan.leastSplitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  leastOf (fun j => i.InnerLeast a merged j recorded) (·.splitCost c automated upper a) (i.splitCost c automated upper a)

/-- 外の巻き込みの超過。外の巻き込みが、同じ親で達成できる最小を超える分。 -/
noncomputable def Task.Plan.outerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  i.outerReach a - i.leastOuterReach a merged recorded

/-- 中の巻き込みの超過。中の巻き込みが、外の巻き込みが最小の相手で達成できる最小を超える分。 -/
noncomputable def Task.Plan.innerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  i.innerReach - i.leastInnerReach a merged recorded

/-- 割り方のエントロピー。割り方の費用が、外と中の巻き込みが最小の相手で達成できる最小の費用を超える分。 -/
noncomputable def Task.Plan.splitEntropy (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Nat :=
  i.splitCost c automated upper a - i.leastSplitCost c automated upper a merged recorded

/-- 比べる相手があれば、外の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_outerLeast {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j recorded) : ∃ j, i.OuterLeast a merged j recorded :=
  leastOf_attained h

/-- 比べる相手があれば、外と中の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_innerLeast {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j recorded) : ∃ j, i.InnerLeast a merged j recorded :=
  leastOf_attained (Task.Plan.exists_outerLeast h)

/-- 健全な割り方は、自分自身と比べられる。 -/
theorem Task.Plan.splitRival_self {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i : Task.Plan} (h : i.HealthyAt a merged recorded) :
    i.SplitRival a merged i recorded :=
  ⟨rfl, h⟩

end Knowledge.Development
