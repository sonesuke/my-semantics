import Knowledge.Development.Task.Plan
import Knowledge.Development.Developer.Model

/-! # リファクタリングを計画に入れる

作業領域にリファクタリングが要るなら、リファクタリングを計画の子として入れ、その作業領域に触れる変更の子に待たせる。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse Admits)

/-- リファクタリング `r` を待たせた計画。 -/
def Task.Plan.waitOn (r p : Task.Plan) : Task.Plan :=
  { p with waitsFor := r :: p.waitsFor }

/-- 先にリファクタリングを置いた割り方。子 `ks` が `r` を待ち、`r` を先頭の子に足す。ほかの子 `os` はそのまま。 -/
def Task.Plan.refactorFirst (i r : Task.Plan) (ks os : List Task.Plan) : Task.Plan :=
  { i with children := r :: (ks.map r.waitOn ++ os) }

/-- 先にリファクタリングを置いた割り方は、健全である。元の割り方が健全で、`r` がリファクタリングで今は Blocked でなく、
待たせる子 `ks` が変更の子であれば成り立つ。`r` が済んでいなければ `r` が進められる子になり、済んでいれば、
`r` を待つ子は元の子と同じく Blocked かどうかが決まるので、元の進められる子がそのまま進められる。 -/
theorem Task.Plan.refactorFirst_healthyAt {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop} {i r : Task.Plan}
    {ks os : List Task.Plan} (hi : i.children = ks ++ os) (h : i.HealthyAt a merged recorded) (hr : r.task.Refactoring)
    (hrb : ¬r.BlockedAt a merged recorded) (hk : ∀ p ∈ ks, ¬p.task.Refactoring) :
    (i.refactorFirst r ks os).HealthyAt a merged recorded := by
  have hdone : ∀ p ∈ ks, (r.waitOn p).DoneAt a merged recorded ↔ p.DoneAt a merged recorded := fun p hp => by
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
    · have hu : ∃ c ∈ i.children, ¬c.DoneAt a merged recorded := by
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
    · exact ⟨r, (hmem _).mpr (.inl rfl), fun hd => hm ((Task.doneAt_iff_of_refactoring hr).mp hd), fun hb => hrb (.inl hb)⟩

/-- リファクタリングを計画に入れる。作業領域にエントロピーがある変更の子は、計画の中のリファクタリングの子を待つ。
入れないなら、理由を書く（逸脱＋理由）。 -/
def Task.Plan.RefactoringPlanned (c : Developer) (a : Artifact) (i : Task.Plan) : Prop :=
  ∀ q ∈ i.children, ¬q.task.Refactoring → 0 < a.entropy c q.task.workArea →
    Admits (∃ w ∈ q.waitsFor, w.task.Refactoring ∧ w ∈ i.children) (q.task.refactoringReason = some ·)

end Knowledge.Development
