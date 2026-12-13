import Knowledge.Development.Task.SplitCompare

/-! # 割り方を書き換える

先にリファクタリングを置く、割り直す、作業領域が重なる子を待たせる。どれも、割り方を辞書式に悪くしないかで見る。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## リファクタリングを先に置く費用

エントロピーがある作業領域に k 個の変更の子が触れるとき、先頭にリファクタリングを足して k 個がそれを待つと、
k 個の子はそれぞれ作業領域の乱れを読まずに済み、代わりにリファクタリングの子が一度だけ読む。
割り方の費用は、作業領域のエントロピーの (k - 1) 倍だけ下がる。`Issue.RefactoringFirst` の費用の裏づけである。
衝突の費用は変えない前提を置く。作業領域 `z` に触れる子は `ks` のすべてで、ほかの子 `os` の作業領域は `z` と重ならない。
足す `r` は今の子でなく、どの子も `r` より先に来ない。`r` が `os` と並行で作業領域が重なれば、衝突が本当に増えるため。 -/

/-- リファクタリング `r` を待たせた計画。 -/
def Task.Plan.waitOn (r p : Task.Plan) : Task.Plan :=
  { p with waitsFor := r :: p.waitsFor }

/-- 先にリファクタリングを置いた割り方。子 `ks` が `r` を待ち、`r` を先頭の子に足す。ほかの子 `os` はそのまま。 -/
def Task.Plan.refactorFirst (i r : Task.Plan) (ks os : List Task.Plan) : Task.Plan :=
  { i with children := r :: (ks.map r.waitOn ++ os) }

/-- リファクタリングを待たせても、子の費用は、見積もりの超過の費用のほかは変わらない。 -/
theorem Task.Plan.childCost_waitOn (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {r p : Task.Plan} (hr : r.task.Refactoring) (hp : ¬p.task.Refactoring)
    (hw : ¬∃ w ∈ p.waitsFor, w.task.Refactoring) :
    (r.waitOn p).childCost c automated upper a + a.entropy c p.task.workArea = p.childCost c automated upper a := by
  have h1 : (r.waitOn p).overrunCost c a = 0 :=
    Task.Plan.overrunCost_of_waits c a ⟨r, List.mem_cons_self .., hr⟩
  have h2 := Task.Plan.overrunCost_of_not_waits c a hp hw
  have hd : (r.waitOn p).deviationCost c upper a + a.entropy c p.task.workArea = p.deviationCost c upper a := by
    unfold Task.Plan.deviationCost
    rw [h1, h2]
    rfl
  have h3 : (r.waitOn p).task.checkCost c automated a = p.task.checkCost c automated a := rfl
  have h4 : (r.waitOn p).refactoringCost c a = p.refactoringCost c a := rfl
  unfold Task.Plan.childCost
  omega

/-- 子を組 `L` で対応させた二つの計画で、対応する子どうしの「先に済んでいなければならない」が一致し、
新しい計画の子のうち対応のないものには前の子がなければ、対応する子どうしの「先に来る」も一致する。 -/
private theorem ordered_iff_of_pairs {i j : Task.Plan} {L : List (Task.Plan × Task.Plan)}
    (h1 : ∀ z ∈ L, z.1 ∈ i.children ∧ z.2 ∈ j.children) (hi : ∀ x ∈ i.children, ∃ z ∈ L, z.1 = x)
    (hj : ∀ x ∈ j.children, (∃ z ∈ L, z.2 = x) ∨ ∀ y ∈ j.children, ¬y.Precedes x)
    (he : ∀ z ∈ L, ∀ w ∈ L, (z.2.Precedes w.2 ↔ z.1.Precedes w.1)) {z w : Task.Plan × Task.Plan}
    (hz : z ∈ L) (hw : w ∈ L) : j.Ordered z.2 w.2 ↔ i.Ordered z.1 w.1 := by
  constructor
  · suffices ∀ b, j.Ordered z.2 b → ∀ w ∈ L, w.2 = b → i.Ordered z.1 w.1 from fun h => this _ h w hw rfl
    intro b h
    induction h with
    | single e =>
      intro w hw hwb; subst hwb
      exact .single ⟨(h1 z hz).1, (h1 w hw).1, (he z hz w hw).mp e.2.2⟩
    | @tail m _ hab e ih =>
      intro w hw hwb; subst hwb
      rcases hj m e.1 with ⟨zm, hzm, rfl⟩ | hn
      · exact .tail (ih zm hzm rfl) ⟨(h1 zm hzm).1, (h1 w hw).1, (he zm hzm w hw).mp e.2.2⟩
      · cases hab with
        | single e' => exact absurd e'.2.2 (hn _ e'.1)
        | tail _ e' => exact absurd e'.2.2 (hn _ e'.1)
  · suffices ∀ b, i.Ordered z.1 b → ∀ w ∈ L, w.1 = b → j.Ordered z.2 w.2 from fun h => this _ h w hw rfl
    intro b h
    induction h with
    | single e =>
      intro w hw hwb; subst hwb
      exact .single ⟨(h1 z hz).2, (h1 w hw).2, (he z hz w hw).mpr e.2.2⟩
    | @tail m _ _ e ih =>
      intro w hw hwb; subst hwb
      obtain ⟨zm, hzm, rfl⟩ := hi _ e.1
      exact .tail (ih zm hzm rfl) ⟨(h1 zm hzm).2, (h1 w hw).2, (he zm hzm w hw).mpr e.2.2⟩

/-- 計画は、自分の待つリファクタリングの一つではない。 -/
private theorem not_mem_waitsFor_self (r : Task.Plan) : r ∉ r.waitsFor := fun h => by
  have := List.sizeOf_lt_of_mem h
  cases r
  simp at this
  omega

/-- 先にリファクタリングを置いた割り方の子と、元の子の対応。`r` を待たせた子と、そのままの子を組 `L` で元の子に対応させると、
対応する子どうしの「先に来る」は一致し、どの子も `r` より先に来ない。`r` が今の子でなく、どの子も `r` より先に来ず、
待たせる子 `ks` が変更の子であれば成り立つ。 -/
private theorem refactorFirst_pairs {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    ∃ L : List (Task.Plan × Task.Plan), L = ks.map (fun p => (p, r.waitOn p)) ++ os.map (fun o => (o, o)) ∧
      (i.refactorFirst r ks os).children = r :: L.map Prod.snd ∧ i.children = L.map Prod.fst ∧
      (∀ z ∈ L, z.2.task = z.1.task) ∧ (∀ y ∈ (i.refactorFirst r ks os).children, ¬y.Precedes r) ∧
      ∀ z ∈ L, ∀ w ∈ L, ((i.refactorFirst r ks os).Ordered z.2 w.2 ↔ i.Ordered z.1 w.1) := by
  let L := ks.map (fun p => (p, r.waitOn p)) ++ os.map (fun o => (o, o))
  have hj : (i.refactorFirst r ks os).children = r :: L.map Prod.snd := by
    simp [L, Task.Plan.refactorFirst, List.map_append, List.map_map, Function.comp_def]
  have hiL : i.children = L.map Prod.fst := by
    simp [L, hi, List.map_append, List.map_map, Function.comp_def]
  have hL : ∀ z ∈ L, z.2.task = z.1.task ∧ (z.2.waitsFor = z.1.waitsFor ∨ z.2.waitsFor = r :: z.1.waitsFor) ∧
      (z.1.task.Refactoring → z.2 = z.1) := by
    intro z hz
    simp only [L, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩ | ⟨o, _, rfl⟩
    · exact ⟨rfl, .inr rfl, fun h => absurd h (hk p hp)⟩
    · exact ⟨rfl, .inl rfl, fun _ => rfl⟩
  have hL1 : ∀ z ∈ L, z.1 ∈ i.children := fun z hz => by
    rw [hiL]; exact List.mem_map_of_mem hz
  have hL2 : ∀ z ∈ L, z.2 ∈ (i.refactorFirst r ks os).children := fun z hz => by
    rw [hj]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hz)
  -- 対応する子どうしの「先に済んでいなければならない」は一致する
  have hpre : ∀ z ∈ L, ∀ w : Task.Plan, ∀ w' : Task.Plan, w'.task = w.task →
      (w'.waitsFor = w.waitsFor ∨ w'.waitsFor = r :: w.waitsFor) → (z.2.Precedes w' ↔ z.1.Precedes w) := by
    intro z hz w w' ht hw
    obtain ⟨hzt, _, hzr⟩ := hL z hz
    have hne : z.1 ≠ r := fun h => hrn.1 (h ▸ hL1 z hz)
    simp only [Task.Plan.Precedes, hzt, ht]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · rw [hzr h1] at h2
        rcases hw with hw | hw
        · rw [hw] at h2; exact .inr ⟨h1, h2⟩
        · rw [hw] at h2
          exact .inr ⟨h1, (List.mem_cons.mp h2).resolve_left hne⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · rw [hzr h1]
        rcases hw with hw | hw
        · exact .inr ⟨h1, hw ▸ h2⟩
        · exact .inr ⟨h1, hw ▸ List.mem_cons_of_mem _ h2⟩
  have hnr : ∀ y ∈ (i.refactorFirst r ks os).children, ¬y.Precedes r := by
    intro y hy
    rw [hj] at hy
    rcases List.mem_cons.mp hy with hyr | hy
    · rw [hyr]
      rintro (⟨q, hq, hqr⟩ | ⟨_, hrr⟩)
      · obtain ⟨jr, hjr⟩ := r.task.changeRequest_of_refactoring hr
        simp [Task.requirements, hjr, Artifact.ChangeRequest.keep] at hqr
      · exact not_mem_waitsFor_self r hrr
    · obtain ⟨zz, hzz, rfl⟩ := List.mem_map.mp hy
      exact fun h => hrn.2 _ (hL1 zz hzz) ((hpre zz hzz r r rfl (.inl rfl)).mp h)
  have hord : ∀ z ∈ L, ∀ w ∈ L, ((i.refactorFirst r ks os).Ordered z.2 w.2 ↔ i.Ordered z.1 w.1) := fun z hz w hw =>
    ordered_iff_of_pairs (fun z hz => ⟨hL1 z hz, hL2 z hz⟩)
      (fun x hx => by rw [hiL] at hx; exact List.mem_map.mp hx)
      (fun x hx => by
        rw [hj] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr hnr
        · exact .inl (List.mem_map.mp hx))
      (fun z hz w hw => hpre z hz w.1 w.2 (hL w hw).1 (hL w hw).2.1) hz hw
  exact ⟨L, rfl, hj, hiL, fun z hz => (hL z hz).1, hnr, hord⟩

/-- 先にリファクタリングを置いても、衝突する組の数は変わらない。作業領域 `z` のリファクタリング `r` が今の子でなく、
どの子も `r` より先に来ず、ほかの子 `os` の作業領域が `z` と重ならなければ成り立つ。`r` を待つ子 `ks` は `r` の後に来るので、
`r` と衝突しない。`os` は作業領域が `z` と重ならないので、`r` と衝突しない。`r` の前の子がないので、`r` を通る新しい順番は、
今の子どうしの並行を変えない。 -/
theorem Task.Plan.conflictCount_refactorFirst {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.workArea = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring) (hos : ∀ o ∈ os, ¬z.Overlaps o.task.workArea)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r ks os).conflictCount = i.conflictCount := by
  let j := i.refactorFirst r ks os
  obtain ⟨L, hL, hj, hiL, hLt, _, hord⟩ := refactorFirst_pairs hi hr hk hrn
  have hnone : ∀ y ∈ L.map Prod.snd, ¬j.Conflicts r y := by
    intro y hy ⟨hov, hpar⟩
    simp only [hL, List.map_append, List.map_map, Function.comp_def, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩ | ⟨o, ho, rfl⟩
    · refine hpar.1 (.single ⟨by rw [hj]; exact List.mem_cons_self, ?_, .inr ⟨hr, List.mem_cons_self⟩⟩)
      rw [hj]
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨(p, r.waitOn p), by rw [hL]; exact List.mem_append_left _ (List.mem_map_of_mem hp), rfl⟩)
    · exact hos o ho (hrz ▸ hov)
  show pairCount j.Conflicts j.children = pairCount i.Conflicts i.children
  rw [hj, pairCount_cons_of_none hnone, hiL, pairCount_map, pairCount_map]
  refine pairCount_congr fun z hz w hw => ?_
  simp only [Task.Plan.Conflicts, Task.Plan.Parallel, hLt z hz, hLt w hw]
  exact and_congr Iff.rfl (and_congr (not_congr (hord z hz w hw)) (not_congr (hord w hw z hz)))

/-- 先にリファクタリングを置いた割り方の費用。作業領域 `z` にエントロピー `e` がある断面で、作業領域 `z` に触れる、どのリファクタリングも
待たない変更の子 `ks`（k 個）に、作業領域 `z` のリファクタリング `r` を待たせて先頭に足すと、割り方の費用は、
k 個の子がそれぞれ読んでいた `e` が消え、`r` が読む `e` が一つ加わる。 -/
theorem Task.Plan.splitCost_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.workArea = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.workArea = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.workArea) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r ks os).splitCost c automated upper a + ks.length * a.entropy c z =
      i.splitCost c automated upper a + a.entropy c z := by
  have hcc := Task.Plan.conflictCount_refactorFirst hi hr hrz (fun p hp => (hk p hp).1) hos hrn
  rw [Task.Plan.splitCost, Task.Plan.splitCost, Task.Plan.conflictCost, Task.Plan.conflictCost, hcc]
  have hrc := Task.Plan.childCost_of_refactoring c automated upper hr hc hf
  rw [hrz] at hrc
  have hks : ∀ ks : List Task.Plan,
      (∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.workArea = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring) →
      ((ks.map r.waitOn).map (·.childCost c automated upper a)).sum + ks.length * a.entropy c z =
        (ks.map (·.childCost c automated upper a)).sum := by
    intro ks hk
    induction ks with
    | nil => simp
    | cons p ks ih =>
      have ⟨hp1, hp2, hp3⟩ := hk p List.mem_cons_self
      have hp := Task.Plan.childCost_waitOn c automated upper a hr hp1 hp3
      rw [hp2] at hp
      have := ih fun q hq => hk q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have := hks ks hk
  simp only [Task.Plan.refactorFirst, hi, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, hrc]
  omega

/-- 作業領域にエントロピーがあり、そこに触れる変更の子が二つ以上あれば、先にリファクタリングを置くと、割り方の費用は真に下がる。 -/
theorem Task.Plan.splitCost_refactorFirst_lt (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.workArea = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.workArea = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.workArea) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r)
    (h2 : 2 ≤ ks.length) (he : 0 < a.entropy c z) :
    (i.refactorFirst r ks os).splitCost c automated upper a < i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz hk hos hrn
  have : 2 * a.entropy c z ≤ ks.length * a.entropy c z := Nat.mul_le_mul_right _ h2
  omega

/-- 作業領域に触れる変更の子が一つだけなら、先にリファクタリングを置いても、割り方の費用は変わらない。
その子が読む乱れを、リファクタリングの子が代わりに読むだけになるため。先にリファクタリングを置かない理由の、費用の裏づけになる。 -/
theorem Task.Plan.splitCost_refactorFirst_single (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r p : Task.Plan}
    {os : List Task.Plan} {z : Map.Zone} (hi : i.children = [p] ++ os) (hr : r.task.Refactoring) (hrz : r.task.workArea = z)
    (hp : ¬p.task.Refactoring ∧ p.task.workArea = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.workArea) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r [p] os).splitCost c automated upper a = i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz (by simpa using hp) hos hrn
  simp only [List.length_singleton, Nat.one_mul] at h
  omega

/-! ## 割り直し

リファクタリングは、振る舞いを変えずに、読む費用を下げる。割り直しは、その Issue の木の版である。
親の要件（根の `task`）を変えずに、子の分け方と、子が待つリファクタリングを書き換え、健全さを保ったまま、割り方を辞書式に悪くしない
（`Task.Plan.SplitNoWorse`）。そのため、割り直しは取り返しのつかなさを増やさず、人が払う費用を下げるのは、取り返しのつかなさが同じときだけである。
先にリファクタリングを置くこと（`Task.Plan.refactorFirst`）は、人が払う費用を下げても、中の巻き込みを増やすので、割り直しではない
（`Task.Plan.not_resplit_refactorFirst`）。 -/

/-- 割り直し。割り方 `i` を `j` に書き換えることが、親の作業を変えず（同じ親の健全な割り方、`Task.Plan.SplitRival`）、
済んだ子を残し、割り方を辞書式に悪くしない。すでに取り込まれた子は取り消せないので、書き換えられるのは済んでいない子だけである。 -/
def Task.Plan.Resplit (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (a : Artifact)
    (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.SplitRival a merged j ∧ (∀ p ∈ i.children, p.DoneAt a merged → p ∈ j.children) ∧
    j.SplitNoWorse c automated upper a i

/-- 割り直しは、済んだ子を残す。 -/
theorem Task.Plan.Resplit.done_mem {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (h : i.Resplit c automated upper a merged j)
    {p : Task.Plan} (hp : p ∈ i.children) (hd : p.DoneAt a merged) : p ∈ j.children :=
  h.2.1 p hp hd

/-- 割り直したあとも、割り方は健全である。 -/
theorem Task.Plan.Resplit.healthyAt {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (h : i.Resplit c automated upper a merged j) :
    j.HealthyAt a merged :=
  h.1.2

/-- 割り直しは、親の要件を保つ。 -/
theorem Task.Plan.Resplit.requirements_eq {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) : j.requirements = i.requirements := by
  simp [Task.Plan.requirements, h.1.1]

/-- 割り直しは、外の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.outerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) : j.outerReach a ≤ i.outerReach a :=
  h.2.2.1

/-- 外の巻き込みが同じなら、割り直しは、中の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.innerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) (ho : j.outerReach a = i.outerReach a) :
    j.innerReach ≤ i.innerReach :=
  (h.2.2.2 ho.symm).1

/-- 外と中の巻き込みが同じなら、割り直しは、人が払う費用を大きくしない。 -/
theorem Task.Plan.Resplit.splitCost_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) (ho : j.outerReach a = i.outerReach a)
    (hn : j.innerReach = i.innerReach) : j.splitCost c automated upper a ≤ i.splitCost c automated upper a :=
  ((h.2.2.2 ho.symm).2 hn.symm)

/-- 同じ親の健全な割り方どうしは、最小の外の巻き込み・最小の中の巻き込み・最小の割り方の費用が等しい。比べる相手は、親の作業だけで決まるため。 -/
theorem Task.Plan.leastSplitCost_eq_of_rival (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) :
    j.leastOuterReach a merged = i.leastOuterReach a merged ∧ j.leastInnerReach a merged = i.leastInnerReach a merged ∧
      j.leastSplitCost c automated upper a merged = i.leastSplitCost c automated upper a merged := by
  have hr : ∀ k, j.SplitRival a merged k ↔ i.SplitRival a merged k := fun k => by
    simp [Task.Plan.SplitRival, hj.1]
  have hs : ∃ k, j.SplitRival a merged k := ⟨j, Task.Plan.splitRival_self hj.2⟩
  have ho : j.leastOuterReach a merged = i.leastOuterReach a merged := leastOf_congr hr hs
  have hro : ∀ k, j.OuterLeast a merged k ↔ i.OuterLeast a merged k := fun k => by
    simp [Task.Plan.OuterLeast, hr k, ho]
  have hn : j.leastInnerReach a merged = i.leastInnerReach a merged :=
    leastOf_congr hro (Task.Plan.exists_outerLeast hs)
  have hrn : ∀ k, j.InnerLeast a merged k ↔ i.InnerLeast a merged k := fun k => by
    simp [Task.Plan.InnerLeast, hro k, hn]
  exact ⟨ho, hn, leastOf_congr hrn (Task.Plan.exists_innerLeast hs)⟩

/-- 割り直しで、外の巻き込みの超過は増えない。外の巻き込みが同じなら中の巻き込みの超過は増えず、外と中の巻き込みが同じなら
割り方のエントロピーは増えない。最小の値は割り直しで変わらず、割り方が辞書式に悪くならないため。 -/
theorem Task.Plan.Resplit.splitEntropy_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) :
    j.outerExcess a merged ≤ i.outerExcess a merged ∧
      (j.outerReach a = i.outerReach a → j.innerExcess a merged ≤ i.innerExcess a merged ∧
        (j.innerReach = i.innerReach →
          j.splitEntropy c automated upper a merged ≤ i.splitEntropy c automated upper a merged)) := by
  obtain ⟨ho, hn, hc⟩ := Task.Plan.leastSplitCost_eq_of_rival c automated upper h.1
  have h1 := h.outerReach_le
  unfold Task.Plan.outerExcess Task.Plan.innerExcess Task.Plan.splitEntropy
  refine ⟨by omega, fun he => ⟨by have := h.innerReach_le he; omega, fun hen => ?_⟩⟩
  have := h.splitCost_le he hen
  omega

/-- 先にリファクタリングを置いた割り方は、健全である。元の割り方が健全で、`r` がリファクタリングで今は Blocked でなく、
待たせる子 `ks` が変更の子であれば成り立つ。`r` が済んでいなければ `r` が進められる子になり、済んでいれば、
`r` を待つ子は元の子と同じく Blocked かどうかが決まるので、元の進められる子がそのまま進められる。 -/
theorem Task.Plan.refactorFirst_healthyAt {a : Artifact} {merged : Task.Plan → Prop} {i r : Task.Plan}
    {ks os : List Task.Plan} (hi : i.children = ks ++ os) (h : i.HealthyAt a merged) (hr : r.task.Refactoring)
    (hrb : ¬r.BlockedAt a merged) (hk : ∀ p ∈ ks, ¬p.task.Refactoring) :
    (i.refactorFirst r ks os).HealthyAt a merged := by
  have hdone : ∀ p ∈ ks, (r.waitOn p).DoneAt a merged ↔ p.DoneAt a merged := fun p hp => by
    simp [Task.Plan.DoneAt, Task.DoneAt, Task.Plan.waitOn, hk p hp]
  have hmem : ∀ q, q ∈ (i.refactorFirst r ks os).children ↔
      q = r ∨ (∃ p ∈ ks, r.waitOn p = q) ∨ q ∈ os := fun q => by
    simp [Task.Plan.refactorFirst]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := h.1 x (by simpa [Task.Plan.atoms, Task.Plan.refactorFirst] using hx)
    rw [hi, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨r.waitOn p, (hmem _).mpr (.inr (.inl ⟨p, hp, rfl⟩)), hxp⟩
    · exact ⟨p, (hmem _).mpr (.inr (.inr hp)), hxp⟩
  · rintro ⟨q, hq, hqd⟩
    by_cases hm : merged r
    · have hu : ∃ c ∈ i.children, ¬c.DoneAt a merged := by
        rcases (hmem q).mp hq with rfl | ⟨p, hp, rfl⟩ | hq
        · exact absurd ((Task.doneAt_iff_of_refactoring hr).mpr hm) hqd
        · exact ⟨p, by rw [hi]; exact List.mem_append_left _ hp, fun hd => hqd ((hdone p hp).mpr hd)⟩
        · exact ⟨q, by rw [hi]; exact List.mem_append_right _ hq, hqd⟩
      obtain ⟨p, hp, hpd, hpb⟩ := h.2 hu
      rw [hi, List.mem_append] at hp
      rcases hp with hp | hp
      · refine ⟨r.waitOn p, (hmem _).mpr (.inr (.inl ⟨p, hp, rfl⟩)), fun hd => hpd ((hdone p hp).mp hd), ?_⟩
        rintro (hb | ⟨w, hw, hwr, hwm⟩)
        · exact hpb (.inl hb)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hwm hm
          · exact hpb (.inr ⟨w, hw, hwr, hwm⟩)
      · exact ⟨p, (hmem _).mpr (.inr (.inr hp)), hpd, hpb⟩
    · exact ⟨r, (hmem _).mpr (.inl rfl), fun hd => hm ((Task.doneAt_iff_of_refactoring hr).mp hd), hrb⟩

/-- 先にリファクタリングを置いても、外の巻き込みは変わらない。リファクタリングは外を巻き込まず、待たせても子の作業は変わらないため。 -/
theorem Task.Plan.outerReach_refactorFirst (a : Artifact) {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) :
    (i.refactorFirst r ks os).outerReach a = i.outerReach a := by
  have hks : ((ks.map r.waitOn).map (·.task.outerReach a)).sum = (ks.map (·.task.outerReach a)).sum := by
    simp [List.map_map, Function.comp_def, Task.Plan.waitOn]
  simp only [Task.Plan.outerReach, Task.Plan.refactorFirst, hi, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, Task.outerReach_of_refactoring hr a, hks, Nat.zero_add]

/-- 先にリファクタリングを置くと、中の巻き込みは、待たせた子の数だけ少なくとも増える。待たせた子がどれも、新しいリファクタリング `r` の
上に積まれ、元の子どうしの順番は変わらないため。`r` が今の子でなく、どの子も `r` より先に来ず、待たせる子 `ks` が変更の子であれば成り立つ。 -/
theorem Task.Plan.innerReach_refactorFirst {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    i.innerReach + ks.length ≤ (i.refactorFirst r ks os).innerReach := by
  classical
  let j := i.refactorFirst r ks os
  obtain ⟨L, hL, hj, hiL, _, hnr, hord⟩ := refactorFirst_pairs hi hr hk hrn
  -- どの子も `r` より先に来ない
  have hno : ∀ x, ¬j.Ordered x r := fun x h => by
    cases h with
    | single e => exact hnr _ e.1 e.2.2
    | tail _ e => exact hnr _ e.1 e.2.2
  -- 元の子に対応する子を待つ子の数は、元の子を待つ子の数と同じ
  have hw : ∀ z ∈ L, j.waiterCount z.2 = i.waiterCount z.1 := fun z hz => by
    simp only [Task.Plan.waiterCount, Task.Plan.waiters]
    rw [hj, hiL, List.filter_cons, ite_eq_right (by simpa using hno z.2), List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    congr 1
    exact List.filter_congr fun w hw => by simp only [Function.comp_def, decide_eq_decide]; exact hord z hz w hw
  have hsum : ((L.map Prod.snd).map j.waiterCount).sum = i.innerReach := by
    rw [Task.Plan.innerReach, hiL, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun z hz => hw z hz
  -- 待たせた子は、どれも `r` を待つ
  have hr' : ks.length ≤ j.waiterCount r := by
    have hsub : (ks.map r.waitOn).filter (fun q => decide (j.Ordered r q)) = ks.map r.waitOn := by
      refine List.filter_eq_self.mpr fun q hq => ?_
      have hqj : q ∈ j.children := by
        simp only [j, Task.Plan.refactorFirst]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hq)
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact decide_eq_true (.single ⟨by simp [j, Task.Plan.refactorFirst], hqj, .inr ⟨hr, List.mem_cons_self⟩⟩)
    have : ((ks.map r.waitOn).filter fun q => decide (j.Ordered r q)).length ≤
        (j.children.filter fun q => decide (j.Ordered r q)).length :=
      (((List.sublist_append_left (ks.map r.waitOn) os).cons r).filter _).length_le
    rw [hsub, List.length_map] at this
    exact this
  show i.innerReach + ks.length ≤ (j.children.map j.waiterCount).sum
  rw [hj, List.map_cons, List.sum_cons, hsum]
  omega

/-- 先にリファクタリングを置くことは、割り直しではない。待たせる変更の子が一つでもあれば、外の巻き込みは変わらず、中の巻き込みが増えるので、
人が払う費用が下がっても（`Task.Plan.splitCost_refactorFirst_lt`）、辞書式には悪くなる。先にリファクタリングを置く決まり
（`Issue.RefactoringFirst`）は逸脱の段の規則なので、中の巻き込みが増えることは、置かない理由になりうる。 -/
theorem Task.Plan.not_resplit_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) (h1 : ks ≠ []) :
    ¬i.Resplit c automated upper a merged (i.refactorFirst r ks os) := fun h => by
  have hn := h.innerReach_le (Task.Plan.outerReach_refactorFirst a hi hr)
  have := Task.Plan.innerReach_refactorFirst hi hr hk hrn
  have := List.length_pos_iff.mpr h1
  omega

/-! ## 作業領域が重なる子を待たせる

作業領域が重なる並行な二つの子の一方を、もう一方の後に来るように割り直すと、その組は衝突しなくなる。子どうしの順番を保つかぎり、
ほかの組は並行でなくなることはあっても、新しく並行にはならないので、衝突は増えない。子の費用を大きくしなければ、
割り方の費用は真に下がる。待たせ方は、待たせる子の前提に、先の子が提案する要件を足す（`Task.Precedes`）か、先の子が
リファクタリングなら、待つリファクタリングに足す（`Task.Plan.waitOn`）。作業領域が重なる開いた Issue を待たせる決まりの、費用の裏づけである。 -/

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
theorem Task.Plan.replace_done_mem {a : Artifact} {merged : Task.Plan → Prop} {i q q' : Task.Plan}
    (hd : ¬q.DoneAt a merged) : ∀ x ∈ i.children, x.DoneAt a merged → x ∈ (i.replace q q').children := by
  classical
  intro x hx hxd
  have hne : x ≠ q := fun h => hd (h ▸ hxd)
  exact List.mem_map.mpr ⟨x, hx, ite_eq_right hne⟩

/-- 子を置き換えることは、置き換えた子が済んでいず、置き換えた割り方が健全で、辞書式に悪くならなければ、割り直しである。 -/
theorem Task.Plan.resplit_replace {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i q q' : Task.Plan} (hh : (i.replace q q').HealthyAt a merged)
    (hd : ¬q.DoneAt a merged) (hle : (i.replace q q').SplitNoWorse c automated upper a i) :
    i.Resplit c automated upper a merged (i.replace q q') :=
  ⟨⟨rfl, hh⟩, Task.Plan.replace_done_mem hd, hle⟩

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
