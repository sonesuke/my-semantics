import Knowledge.Development.Task.SplitPriority
import Knowledge.Development.Task.SplitRefactoring

/-! # 割り直し

進行中の計画を途中で止め、新しく分かったことをもとに、済んだ子を残したまま割り方を考え直す。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-- 割り直し。割り方 `i` を `j` に書き換えることが、親の作業を変えず（同じ親の健全な割り方、`Task.Plan.SplitRival`）、
済んだ子を残し、割り方を辞書式に悪くしない。すでに取り込まれた子は取り消せないので、書き換えられるのは済んでいない子だけである。 -/
def Task.Plan.Resplit (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (a : Artifact)
    (merged : Task.Plan → Prop) (i j : Task.Plan)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.SplitRival a merged j recorded ∧ (∀ p ∈ i.children, p.DoneAt a merged recorded → p ∈ j.children) ∧
    j.SplitNoWorse c automated upper a i

/-- 割り直しは、外の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.outerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j recorded) : j.outerReach a ≤ i.outerReach a :=
  h.2.2.1

/-- 外の巻き込みが同じなら、割り直しは、中の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.innerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j recorded) (ho : j.outerReach a = i.outerReach a) :
    j.innerReach ≤ i.innerReach :=
  (h.2.2.2 ho.symm).1

/-- 外と中の巻き込みが同じなら、割り直しは、人が払う費用を大きくしない。 -/
theorem Task.Plan.Resplit.splitCost_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j recorded) (ho : j.outerReach a = i.outerReach a)
    (hn : j.innerReach = i.innerReach) : j.splitCost c automated upper a ≤ i.splitCost c automated upper a :=
  ((h.2.2.2 ho.symm).2 hn.symm)

/-- 割り直しを重ねても、割り直しである。 -/
theorem Task.Plan.Resplit.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i j k : Task.Plan} (hij : i.Resplit c automated upper a merged j recorded)
    (hjk : j.Resplit c automated upper a merged k recorded) : i.Resplit c automated upper a merged k recorded :=
  ⟨⟨hjk.1.1.trans hij.1.1, hjk.1.2⟩, fun p hp hd => hjk.2.1 p (hij.2.1 p hp hd) hd, hjk.2.2.trans hij.2.2⟩

/-- 健全な割り方には、どの割り直しより辞書式に悪くない割り直しがある。外の巻き込み、中の巻き込み、割り方の費用の順に、
最小のものを選べばよい。見込みが外れたときに求める割り直し（`ProjectManager.Norm.reconsidered`）が、
いつも手当てで満たせることの裏づけになる。 -/
theorem Task.Plan.exists_resplit_best (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i : Task.Plan} (h : i.HealthyAt a merged recorded) :
    ∃ j, i.Resplit c automated upper a merged j recorded ∧
      ∀ k, j.Resplit c automated upper a merged k recorded → j.SplitNoWorse c automated upper a k := by
  have hi : i.Resplit c automated upper a merged i recorded :=
    ⟨Task.Plan.splitRival_self h, fun _ hp _ => hp, Task.Plan.SplitNoWorse.refl c automated upper a i⟩
  obtain ⟨_, ⟨j1, hj1, rfl⟩, ho⟩ := exists_least
    (P := fun n => ∃ j, i.Resplit c automated upper a merged j recorded ∧ j.outerReach a = n) ⟨_, i, hi, rfl⟩
  obtain ⟨_, ⟨j2, ⟨hj2, hj2o⟩, rfl⟩, hn⟩ := exists_least
    (P := fun n => ∃ j, (i.Resplit c automated upper a merged j recorded ∧ j.outerReach a = j1.outerReach a) ∧
      j.innerReach = n) ⟨_, j1, ⟨hj1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, ⟨⟨hj, hjo⟩, hjn⟩, rfl⟩, hm⟩ := exists_least
    (P := fun m => ∃ j, ((i.Resplit c automated upper a merged j recorded ∧ j.outerReach a = j1.outerReach a) ∧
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

/-! ## 作業領域が重なる子を待たせる

作業領域が重なる並行な二つの子の一方を、もう一方の後に来るように割り直すと、その組は衝突しなくなる。子どうしの順番を保つかぎり、
ほかの組は並行でなくなることはあっても、新しく並行にはならないので、衝突は増えない。子の費用を大きくしなければ、
割り方の費用は真に下がる。待たせ方は、待たせる子の前提に、先の子が提案する要件を足す（`Task.Precedes`）か、先の子が
リファクタリングなら、待つリファクタリングに足す（`Task.Plan.waitOn`）。 -/

private theorem sum_map_le {f g : Task.Plan → Nat} {l : List Task.Plan} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

/-- 衝突していた組を順番に並べると、割り方の費用は真に下がる。子を `f` で写して割り直し、写しが子の費用を大きくせず、
作業領域を変えず、子どうしの「先に済んでいなければならない」を保ち、衝突していた二つの子 `p`・`q` について `p` の写しが
`q` の写しより先に来るなら成り立つ。衝突の組は増えず、`p`・`q` の組が一つ減るため。 -/
theorem Task.Plan.splitCost_lt_of_ordered (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i j : Task.Plan} {f : Task.Plan → Task.Plan} (hj : j.children = i.children.map f)
    (hcost : ∀ x ∈ i.children, (f x).childCost c automated upper a ≤ x.childCost c automated upper a)
    (hz : ∀ x ∈ i.children, (f x).task.workArea = x.task.workArea)
    (hp : ∀ x ∈ i.children, ∀ y ∈ i.children, x.Precedes y → (f x).Precedes (f y)) {p q : Task.Plan}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hpq : (f p).Precedes (f q))
    (hjus : 0 < c.justify) : j.splitCost c automated upper a < i.splitCost c automated upper a := by
  have hm : ∀ x ∈ i.children, f x ∈ j.children := fun x hx => hj ▸ List.mem_map_of_mem hx
  have hpm : p ∈ i.children ∧ q ∈ i.children := by
    rcases hs with hs | hs
    · exact ⟨hs.subset (by simp), hs.subset (by simp)⟩
    · exact ⟨hs.subset (by simp), hs.subset (by simp)⟩
  have hle : ∀ x ∈ i.children, ∀ y ∈ i.children, j.Conflicts (f x) (f y) → i.Conflicts x y :=
    fun x hx y hy h => ⟨by rw [← hz x hx, ← hz y hy]; exact h.1,
      fun ho => h.2.1 (Task.Plan.Ordered.map hm hp ho), fun ho => h.2.2 (Task.Plan.Ordered.map hm hp ho)⟩
  have hn : ¬j.Conflicts (f p) (f q) := fun h => h.2.1 (.single ⟨hm p hpm.1, hm q hpm.2, hpq⟩)
  have hlt : j.conflictCount < i.conflictCount := by
    unfold Task.Plan.conflictCount
    rw [hj, pairCount_map]
    rcases hs with hs | hs
    · exact pairCount_lt hle hs hc hn
    · exact pairCount_lt hle hs hc.symm fun h => hn h.symm
  have hsum : (j.children.map (·.childCost c automated upper a)).sum ≤
      (i.children.map (·.childCost c automated upper a)).sum := by
    rw [hj, List.map_map]
    exact sum_map_le hcost
  have := Nat.mul_lt_mul_of_pos_left hlt hjus
  unfold Task.Plan.splitCost Task.Plan.conflictCost
  omega

/-- 前提とする要件 `r` を足した計画。`r` を提案する子の後に来る。 -/
def Task.Plan.after (q : Task.Plan) (r : Requirement) : Task.Plan :=
  { q with task := { q.task with prerequisites := r :: q.task.prerequisites } }

/-- 前提とする要件を足しても、子の費用は変わらない。子の費用は、変更要件と作業領域と待つリファクタリングで決まり、前提によらないため。 -/
theorem Task.Plan.childCost_after (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (q : Task.Plan) (r : Requirement) :
    (q.after r).childCost c automated upper a = q.childCost c automated upper a :=
  rfl

/-- リファクタリングを待たせても、子の費用は大きくならない。見積もりを超える見込みがなくなることはあっても、ほかは変わらないため。 -/
theorem Task.Plan.childCost_waitOn_le (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {r : Task.Plan} (hr : r.task.Refactoring) (q : Task.Plan) :
    (r.waitOn q).childCost c automated upper a ≤ q.childCost c automated upper a := by
  have h1 : (r.waitOn q).overrunCost c a = 0 := Task.Plan.overrunCost_of_waits c a ⟨r, List.mem_cons_self, hr⟩
  have hd : (r.waitOn q).deviationCost c upper a ≤ q.deviationCost c upper a := by
    unfold Task.Plan.deviationCost
    rw [h1]
    exact Nat.le_add_right _ _
  exact Nat.add_le_add_right (Nat.add_le_add_left hd _) _

open Classical in
/-- 子 `q` を `q'` に置き換えた割り方。ほかの子はそのまま。 -/
noncomputable def Task.Plan.replace (i q q' : Task.Plan) : Task.Plan :=
  { i with children := i.children.map fun x => if x = q then q' else x }

/-- 子を置き換えても、済んだ子は残る。置き換えた子 `q` が済んでいなければ成り立つ。 -/
theorem Task.Plan.replace_done_mem {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i q q' : Task.Plan}
    (hd : ¬q.DoneAt a merged recorded) : ∀ x ∈ i.children, x.DoneAt a merged recorded → x ∈ (i.replace q q').children := by
  classical
  intro x hx hxd
  have hne : x ≠ q := fun h => hd (h ▸ hxd)
  exact List.mem_map.mpr ⟨x, hx, ite_eq_right hne⟩

/-- 作業領域が重なる並行な二つの子の一方 `q` の前提に、もう一方 `p` が提案する要件 `r` を足して、`p` の後に来るように割り直すと、
割り方の費用は真に下がる。子の費用は変わらない（`Task.Plan.childCost_after`）。`q` はリファクタリングでない子に限る。
リファクタリングは、ほかの子の待つリファクタリングとして指されているので、置き換えるとその順番が切れるため。 -/
theorem Task.Plan.splitCost_replace_after_lt (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) (a : Artifact) {i p q : Task.Plan} {r : Requirement}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hr : r ∈ p.requirements)
    (hq : ¬q.task.Refactoring) (hjus : 0 < c.justify) :
    (i.replace q (q.after r)).splitCost c automated upper a < i.splitCost c automated upper a := by
  classical
  let f : Task.Plan → Task.Plan := fun x => if x = q then q.after r else x
  have hreq : ∀ x, (f x).task.requirements = x.task.requirements := fun x => by
    simp only [f]; split <;> (subst_vars; rfl)
  have hpre : ∀ y, ∀ s ∈ y.task.prerequisites, s ∈ (f y).task.prerequisites := fun y s hmem => by
    simp only [f]; split
    · subst_vars; exact List.mem_cons_of_mem _ hmem
    · exact hmem
  have hwf : ∀ y, (f y).waitsFor = y.waitsFor := fun y => by
    simp only [f]; split <;> (subst_vars; rfl)
  refine Task.Plan.splitCost_lt_of_ordered c automated upper a (f := f) rfl (fun x _ => ?_) (fun x _ => ?_)
    (fun x _ y _ h => ?_) hs hc ?_ hjus
  · simp only [f]; split
    · subst_vars; exact Nat.le_of_eq (Task.Plan.childCost_after c automated upper a _ r)
    · exact Nat.le_refl _
  · simp only [f]; split <;> (subst_vars; rfl)
  · rcases h with ⟨s, hs1, hs2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨s, hpre y s hs1, (hreq x).symm ▸ hs2⟩
    · have hne : x ≠ q := fun h => hq (h ▸ h1)
      have hfx : f x = x := ite_eq_right hne
      exact .inr ⟨by rw [hfx]; exact h1, by rw [hfx, hwf]; exact h2⟩
  · have hfq : f q = q.after r := ite_eq_left rfl
    exact .inl ⟨r, by rw [hfq]; exact List.mem_cons_self, (hreq p).symm ▸ hr⟩

/-- 作業領域が重なる並行な二つの子の一方 `q` を、もう一方のリファクタリング `p` を待つように割り直すと、割り方の費用は真に下がる。
子の費用は大きくならない（`Task.Plan.childCost_waitOn_le`）。リファクタリングは要件を提案しないので、前提に要件を足す形では待たせられない。 -/
theorem Task.Plan.splitCost_replace_waitOn_lt (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) (a : Artifact) {i p q : Task.Plan}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hp : p.task.Refactoring)
    (hq : ¬q.task.Refactoring) (hjus : 0 < c.justify) :
    (i.replace q (p.waitOn q)).splitCost c automated upper a < i.splitCost c automated upper a := by
  classical
  let f : Task.Plan → Task.Plan := fun x => if x = q then p.waitOn q else x
  have htask : ∀ x, (f x).task = x.task := fun x => by
    simp only [f]; split <;> (subst_vars; rfl)
  have hwf : ∀ y, ∀ w ∈ y.waitsFor, w ∈ (f y).waitsFor := fun y w hw => by
    simp only [f]; split
    · subst_vars; exact List.mem_cons_of_mem _ hw
    · exact hw
  refine Task.Plan.splitCost_lt_of_ordered c automated upper a (f := f) rfl (fun x _ => ?_) (fun x _ => by rw [htask])
    (fun x _ y _ h => ?_) hs hc ?_ hjus
  · simp only [f]; split
    · subst_vars; exact Task.Plan.childCost_waitOn_le c automated upper a hp _
    · exact Nat.le_refl _
  · rcases h with h | ⟨h1, h2⟩
    · exact .inl (by rw [htask, htask]; exact h)
    · have hne : x ≠ q := fun h => hq (h ▸ h1)
      have hfx : f x = x := ite_eq_right hne
      exact .inr ⟨by rw [hfx]; exact h1, by rw [hfx]; exact hwf y x h2⟩
  · have hne : p ≠ q := fun h => hq (h ▸ hp)
    have hfp : f p = p := ite_eq_right hne
    have hfq : f q = p.waitOn q := ite_eq_left rfl
    rw [hfp, hfq]
    exact .inr ⟨hp, List.mem_cons_self⟩

end Knowledge.Development
