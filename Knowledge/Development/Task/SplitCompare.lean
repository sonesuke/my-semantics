import Knowledge.Development.Task.SplitCost

/-! # 割り方を比べる

取り返しのつかなさ（外の巻き込み・中の巻き込み）と人が払う費用で、割り方を辞書式に比べ、同じ親の健全な割り方と比べる程度でうまさを測る。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 取り返しのつかなさ

間違えたときに戻すのが高いもの、戻せないものは、人が払う費用より優先する。人が払う費用をどれだけ下げても、
取り返しのつかなさが増える埋め合わせにはならない。取り返しのつかなさには、二つある。
- 外の巻き込み：外から見える振る舞いの変化。本番に出ると、利用者の操作やデータが残るので、戻せない（`Task.outerReach`）。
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

/-- 割り方の外の巻き込み（見込み）。子ごとの外の巻き込みの和。子はどれも、マージされれば外に出うるので、
途中の子が外に出した振る舞いを後の子が変え直す割り方は、そのぶん大きくなる。 -/
noncomputable def Task.Plan.outerReach (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.task.outerReach a)).sum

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

/-- 外の巻き込みが大きい割り方は、人が払う費用がどれだけ小さくても、悪くないとは言えない。 -/
theorem Task.Plan.not_splitNoWorse_of_outerReach_lt {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {i j : Task.Plan} (h : i.outerReach a < j.outerReach a) :
    ¬j.SplitNoWorse c automated upper a i :=
  fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hn.1)

/-- 外の巻き込みが同じで、中の巻き込みが大きい割り方は、人が払う費用がどれだけ小さくても、悪くないとは言えない。 -/
theorem Task.Plan.not_splitNoWorse_of_innerReach_lt {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {i j : Task.Plan} (ho : j.outerReach a = i.outerReach a)
    (h : i.innerReach < j.innerReach) : ¬j.SplitNoWorse c automated upper a i :=
  fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (hn.2 ho.symm).1)

/-- 外の巻き込みも中の巻き込みも同じなら、悪くないことは、人が払う費用が大きくないことである。 -/
theorem Task.Plan.splitNoWorse_iff_of_eq {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {i j : Task.Plan} (ho : j.outerReach a = i.outerReach a) (hn : j.innerReach = i.innerReach) :
    j.SplitNoWorse c automated upper a i ↔ j.splitCost c automated upper a ≤ i.splitCost c automated upper a :=
  ⟨fun h => (h.2 ho.symm).2 hn.symm, fun h => ⟨Nat.le_of_eq ho, fun _ => ⟨Nat.le_of_eq hn, fun _ => h⟩⟩⟩

/-! ## 割り方のうまさ

割り方が正しいか（`Task.Plan.HealthyAt`）は二択でしか言えない。うまさには、割る費用と、逸脱・人が確かめる費用のあいだにトレードオフがあり、
線を引くと恣意的になるので、程度として持つ。同じ親の、別の健全な割り方と比べる。比べ方は辞書式なので、うまさも段ごとに持つ。
外の巻き込みの超過は、相手の中の最小との差。中の巻き込みの超過は、外の巻き込みが最小の相手の中の最小との差。
割り方のエントロピー（人が払う費用の超過）は、外と中の巻き込みが最小の相手の中の最小との差。
ソースの適合（条件）と、読む費用・エントロピー（`Artifact.entropy`、程度）の関係と同じ形である。 -/

/-- 比べる相手の割り方。同じ親の作業（根の `task`、つまり親の要件）を、断面 `a` で健全に割る計画。
待つリファクタリングと子の分け方は、割り方の一部なので、違ってよい。 -/
def Task.Plan.SplitRival (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  j.task = i.task ∧ j.HealthyAt a merged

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

theorem leastOf_congr {P Q : Task.Plan → Prop} {f : Task.Plan → Nat} {d d' : Nat}
    (hpq : ∀ k, P k ↔ Q k) (h : ∃ j, P j) : leastOf P f d = leastOf Q f d' := by
  obtain ⟨x, hx, hxe⟩ := leastOf_attained (f := f) (d := d) h
  obtain ⟨y, hy, hye⟩ := leastOf_attained (f := f) (d := d') (let ⟨j, hj⟩ := h; ⟨j, (hpq j).mp hj⟩)
  have := leastOf_le (f := f) (d := d) ((hpq y).mpr hy)
  have := leastOf_le (f := f) (d := d') ((hpq x).mp hx)
  omega

/-- 最小の外の巻き込み。比べる相手の外の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastOuterReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.SplitRival a merged) (·.outerReach a) (i.outerReach a)

/-- 外の巻き込みが最小の相手。 -/
def Task.Plan.OuterLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.SplitRival a merged j ∧ j.outerReach a = i.leastOuterReach a merged

/-- 最小の中の巻き込み。外の巻き込みが最小の相手の中の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastInnerReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.OuterLeast a merged) Task.Plan.innerReach i.innerReach

/-- 外と中の巻き込みが最小の相手。 -/
def Task.Plan.InnerLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.OuterLeast a merged j ∧ j.innerReach = i.leastInnerReach a merged

/-- 最小の割り方の費用。外と中の巻き込みが最小の相手の、割り方の費用のうち、最小のもの。相手がなければ、今の費用とする。
取り返しのつかなさが最小でない相手の費用は、どれだけ小さくても比べない。 -/
noncomputable def Task.Plan.leastSplitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.InnerLeast a merged) (·.splitCost c automated upper a) (i.splitCost c automated upper a)

/-- 外の巻き込みの超過。外の巻き込みが、同じ親で達成できる最小を超える分。 -/
noncomputable def Task.Plan.outerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.outerReach a - i.leastOuterReach a merged

/-- 中の巻き込みの超過。中の巻き込みが、外の巻き込みが最小の相手で達成できる最小を超える分。 -/
noncomputable def Task.Plan.innerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.innerReach - i.leastInnerReach a merged

/-- 割り方のエントロピー。割り方の費用が、外と中の巻き込みが最小の相手で達成できる最小の費用を超える分。 -/
noncomputable def Task.Plan.splitEntropy (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.splitCost c automated upper a - i.leastSplitCost c automated upper a merged

/-- 最小の外の巻き込みは、比べる相手のどれの外の巻き込みより大きくない。 -/
theorem Task.Plan.leastOuterReach_le {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) : i.leastOuterReach a merged ≤ j.outerReach a :=
  leastOf_le hj

/-- 最小の中の巻き込みは、外の巻き込みが最小の相手のどれの中の巻き込みより大きくない。 -/
theorem Task.Plan.leastInnerReach_le {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.OuterLeast a merged j) : i.leastInnerReach a merged ≤ j.innerReach :=
  leastOf_le hj

/-- 最小の割り方の費用は、外と中の巻き込みが最小の相手のどれの費用より大きくない。 -/
theorem Task.Plan.leastSplitCost_le (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.InnerLeast a merged j) :
    i.leastSplitCost c automated upper a merged ≤ j.splitCost c automated upper a :=
  leastOf_le hj

/-- 比べる相手があれば、外の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_outerLeast {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j) : ∃ j, i.OuterLeast a merged j :=
  leastOf_attained h

/-- 比べる相手があれば、外と中の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_innerLeast {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j) : ∃ j, i.InnerLeast a merged j :=
  leastOf_attained (Task.Plan.exists_outerLeast h)

/-- 比べる相手があれば、最小の割り方の費用は、外と中の巻き込みが最小の相手のどれかの費用である。 -/
theorem Task.Plan.leastSplitCost_attained (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : ∃ j, i.SplitRival a merged j) :
    ∃ j, i.InnerLeast a merged j ∧ j.splitCost c automated upper a = i.leastSplitCost c automated upper a merged :=
  leastOf_attained (Task.Plan.exists_innerLeast h)

/-- 健全な割り方は、自分自身と比べられる。 -/
theorem Task.Plan.splitRival_self {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    i.SplitRival a merged i :=
  ⟨rfl, h⟩

/-- 健全な割り方では、外の巻き込みの超過、中の巻き込みの超過、割り方のエントロピーがどれも 0 であることと、
同じ親のどの健全な割り方と比べても悪くない（`Task.Plan.SplitNoWorse`）ことは一致する。 -/
theorem Task.Plan.splitEntropy_eq_zero_iff (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    (i.outerExcess a merged = 0 ∧ i.innerExcess a merged = 0 ∧ i.splitEntropy c automated upper a merged = 0) ↔
      ∀ j, i.SplitRival a merged j → i.SplitNoWorse c automated upper a j := by
  have hs : ∃ j, i.SplitRival a merged j := ⟨i, Task.Plan.splitRival_self h⟩
  have hio := Task.Plan.leastOuterReach_le (Task.Plan.splitRival_self h)
  unfold Task.Plan.outerExcess Task.Plan.innerExcess Task.Plan.splitEntropy
  constructor
  · rintro ⟨h1, h2, h3⟩ j hj
    have hjo := Task.Plan.leastOuterReach_le hj
    refine ⟨by show i.outerReach a ≤ j.outerReach a; omega, fun he => ?_⟩
    have hjl : i.OuterLeast a merged j := ⟨hj, by omega⟩
    have hjn := Task.Plan.leastInnerReach_le hjl
    refine ⟨by show i.innerReach ≤ j.innerReach; omega, fun hn => ?_⟩
    have hjc := Task.Plan.leastSplitCost_le c automated upper (⟨hjl, by omega⟩ : i.InnerLeast a merged j)
    show i.splitCost c automated upper a ≤ j.splitCost c automated upper a
    omega
  · intro hm
    obtain ⟨j0, hj0, hj0e⟩ := Task.Plan.exists_outerLeast hs
    have h0 : i.outerReach a ≤ j0.outerReach a := (hm j0 hj0).1
    have hio' : i.OuterLeast a merged i := ⟨Task.Plan.splitRival_self h, by omega⟩
    obtain ⟨j1, ⟨hj1, hj1o⟩, hj1n⟩ := Task.Plan.exists_innerLeast hs
    have h1 : i.innerReach ≤ j1.innerReach := ((hm j1 hj1).2 (by omega)).1
    have hin := Task.Plan.leastInnerReach_le hio'
    have hil : i.InnerLeast a merged i := ⟨hio', by omega⟩
    obtain ⟨j2, ⟨⟨hj2, hj2o⟩, hj2n⟩, hj2e⟩ := Task.Plan.leastSplitCost_attained c automated upper hs
    have h2 : i.splitCost c automated upper a ≤ j2.splitCost c automated upper a :=
      ((hm j2 hj2).2 (by omega)).2 (by omega)
    have := Task.Plan.leastSplitCost_le c automated upper hil
    exact ⟨by omega, by omega, by omega⟩

/-- 同じ親に、外の巻き込みがより小さい健全な割り方があれば、外の巻き込みの超過は正である。 -/
theorem Task.Plan.outerExcess_pos_of_lower {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) (hlt : j.outerReach a < i.outerReach a) : 0 < i.outerExcess a merged := by
  have := Task.Plan.leastOuterReach_le hj
  unfold Task.Plan.outerExcess
  omega

/-- 同じ親の、外の巻き込みが最小の健全な割り方に、中の巻き込みがより小さいものがあれば、中の巻き込みの超過は正である。 -/
theorem Task.Plan.innerExcess_pos_of_lower {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.OuterLeast a merged j) (hlt : j.innerReach < i.innerReach) : 0 < i.innerExcess a merged := by
  have := Task.Plan.leastInnerReach_le hj
  unfold Task.Plan.innerExcess
  omega

/-- 同じ親の、外と中の巻き込みが最小の健全な割り方に、より費用の小さいものがあれば、割り方のエントロピーは正である。
取り返しのつかなさが最小でない割り方は、どれだけ安くても、エントロピーを正にしない。 -/
theorem Task.Plan.splitEntropy_pos_of_cheaper (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.InnerLeast a merged j)
    (hlt : j.splitCost c automated upper a < i.splitCost c automated upper a) :
    0 < i.splitEntropy c automated upper a merged := by
  have := Task.Plan.leastSplitCost_le c automated upper hj
  unfold Task.Plan.splitEntropy
  omega

end Knowledge.Development
