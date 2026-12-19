import Knowledge.Development.Task.Model

/-! # 計画のモデル

計画は、Task の木。子の作業と、先に済んでいるべきリファクタリング、木の外で待つ根を持ち、着手の順番と状態（Blocked・済んだ）と健全さを定める。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- Task の計画。子を持つ節では、子の成果をまとめて取り込む仕事を根の Task が表す。
子を並べた順に着手する必要はなく、着手の順番は前提要件、待つリファクタリング、外部の根から決まる。
リファクタリングは要件を提案しないので、要件の前提だけでは「先にリファクタリングして、それから変更」を表せない。
そこで、待つリファクタリングの計画を別に持つ。 -/
structure Task.Plan where
  task : Task               -- この節の作業
  children : List Task.Plan -- 子の作業の計画
  waitsFor : List Task.Plan := [] -- 先に済んでいるべきリファクタリングの計画
  externalRoots : List Task.Plan := [] -- 木の外で、済むまで着手を待つ根

/-! ## 構造化された計画 -/

/-- 計画の根の Task が提案する要件。 -/
def Task.Plan.requirements (p : Task.Plan) : List Requirement := p.task.requirements

/-- 計画の根の Task が提案する要件の葉。 -/
def Task.Plan.atoms (p : Task.Plan) : List Proposition := p.task.changeRequest.atoms

/-- 葉の命題がすべて成り立てば、Task が提案する要件はすべて成り立つ。要件はすべてのかつで分けたものなので、
要件が満たされたかは、葉の命題一つずつで判断できる。 -/
theorem Task.Plan.requirements_hold_of_atoms (i : Task.Plan) {a : Artifact} (h : ∀ p ∈ i.atoms, p.Holds a) :
    ∀ r ∈ i.requirements, r.Holds a := by
  intro r hr p hp
  exact h p (List.mem_flatten.mpr ⟨r.atoms, List.mem_map.mpr ⟨r, hr, rfl⟩, hp⟩)

/-! ## 親子 -/

/-- 末端の計画。子を持たない。変更とリファクタリングの葉には PR が応える。 -/
def Task.Plan.Leaf (i : Task.Plan) : Prop :=
  i.children = []

/-- 子が親の要件を覆う。親の要件一つずつは、どれも、いずれかの子の要件一つである。 -/
def Task.Plan.Covered (i : Task.Plan) : Prop :=
  ∀ p ∈ i.atoms, ∃ c ∈ i.children, p ∈ c.atoms

/-- 子が親の要件を覆っていれば、子の要件がすべて成り立つとき、親の要件もすべて成り立つ。 -/
theorem Task.Plan.requirements_hold_of_children (i : Task.Plan) (hc : i.Covered) {a : Artifact}
    (h : ∀ c ∈ i.children, ∀ r ∈ c.requirements, r.Holds a) : ∀ r ∈ i.requirements, r.Holds a := by
  apply i.requirements_hold_of_atoms
  intro p hp
  obtain ⟨c, hc, hpc⟩ := hc p hp
  simp only [Task.Plan.atoms, Task.ChangeRequest.atoms, List.mem_flatten, List.mem_map] at hpc
  obtain ⟨_, ⟨r, hr, rfl⟩, hpr⟩ := hpc
  exact h c hc r hr p hpr

/-! ## 順番と状態

順番は Task どうしの要件で決まる構造、済んだ・Blocked は今の成果物に対して決まる状態。 -/

/-- 先に済んでいなければならない。`b` が前提とする要件を `a` が提案しているか、`a` は `b` が待つリファクタリングである。 -/
def Task.Plan.Precedes (a b : Task.Plan) : Prop :=
  a.task.Precedes b.task ∨ (a.task.Refactoring ∧ a ∈ b.waitsFor)

/-- 計画の根の Task が済んだ。取り込みは計画ごと、品質保証の記録は作業と断面ごとに渡す。記録がなければ未実施とする。 -/
def Task.Plan.DoneAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.task.DoneAt a (refactoringMerged i) (recorded i.task a)

/-- 検算。ある断面でのみ実施を記録した品質保証は、その断面でのみ済んでいる。 -/
example {i : Task.Plan} (h : i.task.QualityAssurance) (a b : Artifact) :
    i.DoneAt a (fun _ => False) (fun t x => t = i.task ∧ x = b) ↔ a = b := by
  simp [Task.Plan.DoneAt, Task.doneAt_iff_of_qualityAssurance h]

/-- 内部の行き詰まり。前提とする要件のどれかが成果物にまだ取り込まれていないか、待つリファクタリングのどれかがまだ取り込まれていない。 -/
def Task.Plan.InternallyBlockedAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  i.task.BlockedAt a ∨ ∃ w ∈ i.waitsFor, w.task.Refactoring ∧ ¬refactoringMerged w

/-- 木の外で待つ根がすべて済んだ。 -/
def Task.Plan.ExternalDone (i : Task.Plan) (a : Artifact) (merged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  ∀ w ∈ i.externalRoots, w.DoneAt a merged recorded

/-- 着手を妨げるのは、内部の前提の不足か、まだ済んでいない外部の根。 -/
def Task.Plan.BlockedAt (i : Task.Plan) (a : Artifact) (merged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.InternallyBlockedAt a merged ∨ ¬i.ExternalDone a merged recorded

/-- 根を待つ間は着手できない。 -/
theorem Task.Plan.blockedAt_of_external {i w : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (hw : w ∈ i.externalRoots) (hn : ¬w.DoneAt a merged recorded) : i.BlockedAt a merged recorded :=
  .inr fun hd => hn (hd w hw)

/-- 前提とする要件を提案する Task の要件が、どれもまだ取り込まれていなければ、Blocked。 -/
theorem Task.Plan.blockedAt_of_precedes {i j : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (h : i.task.Precedes j.task) (hn : ∀ r ∈ i.requirements, r ∉ a.spec.requirements) : j.BlockedAt a merged recorded := by
  obtain ⟨r, hrj, hri⟩ := h
  exact .inl (.inl ⟨r, hrj, hn r hri⟩)

/-- 待つリファクタリングがまだ取り込まれていなければ、Blocked。 -/
theorem Task.Plan.blockedAt_of_waitsFor {i j : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (hr : i.task.Refactoring) (hw : i ∈ j.waitsFor) (hn : ¬merged i) : j.BlockedAt a merged recorded :=
  .inl (.inr ⟨i, hw, hr, hn⟩)

/-- 仕掛り可能。済んでおらず、leaf で、詰め終わっていて、Blocked でない。順番や並行して進められるかは、書かなくてもここから分かる。
リファクタリングの末端の計画 も、取り込まれるまでは作業の候補になる。 -/
def Task.Plan.StartableAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  ¬i.DoneAt a refactoringMerged recorded ∧ i.Leaf ∧ i.task.changeRequest.Refined ∧ ¬i.BlockedAt a refactoringMerged recorded

/-- 外の根が済めば、ほかに妨げのない未完の leaf に着手できる。 -/
theorem Task.Plan.startableAt_of_externalDone {i : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (hd : ¬i.DoneAt a merged recorded) (hl : i.Leaf) (hr : i.task.changeRequest.Refined)
    (hb : ¬i.InternallyBlockedAt a merged) (he : i.ExternalDone a merged recorded) : i.StartableAt a merged recorded :=
  ⟨hd, hl, hr, fun h => h.elim hb (fun hn => hn he)⟩

/-! ## 健全な計画 -/

/-- 進められる。済んでいない子があれば、その中に内部の前提がそろった子がある。子の順番に循環がなく、前提が閉じていれば、成り立つ（`Task.Plan.progressingAt_of_acyclic`）。 -/
def Task.Plan.ProgressingAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  (∃ c ∈ i.children, ¬c.DoneAt a refactoringMerged recorded) →
    ∃ c ∈ i.children, ¬c.DoneAt a refactoringMerged recorded ∧ ¬c.InternallyBlockedAt a refactoringMerged

/-- 子の順番に循環がない。子どうしの「先に済んでいなければならない」をたどっても、同じ子に戻らない。
子は有限なので、どの子から順番をさかのぼっても、いつか前のない子に行き着く（整礎）。 -/
def Task.Plan.Acyclic (i : Task.Plan) : Prop :=
  WellFounded fun a b => a ∈ i.children ∧ b ∈ i.children ∧ a.Precedes b

/-- 待ちを足しても、循環は生まれない。整礎な順番 `R` に、`v` の後に来ないもの（`S`）から `v` への待ちを足した順番は、整礎である。
写し `h` で引き戻した形で述べる。足したあとの順番 `R'` の前後は、`h` で写すと、元の前後か、足した待ちになる。
`v` の後に来るものが `v` を待つと、`v` → … → `x` → `v` と戻るので、足す待ちの元を `v` の後に来ないものに限る。 -/
theorem Task.Plan.wellFounded_of_waits_added {α : Type} {R R' : α → α → Prop} (hR : WellFounded R) (h : α → α)
    {v : α} {S : α → Prop} (hS : ∀ x, S x → x ≠ v ∧ ¬Relation.TransGen R v x)
    (hR' : ∀ a b, R' a b → R (h a) (h b) ∨ (h b = v ∧ S (h a))) : WellFounded R' := by
  let R₁ : α → α → Prop := fun a b => R a b ∨ (b = v ∧ S a)
  -- `v` の後に来ないものは、足したあとの順番でも、さかのぼると止まる
  have hfree : ∀ y, ¬(y = v ∨ Relation.TransGen R v y) → Acc R₁ y := by
    intro y
    induction y using hR.induction with
    | _ y ih =>
      intro hy
      refine ⟨_, fun a hab => ?_⟩
      rcases hab with hab | ⟨rfl, _⟩
      · refine ih a hab fun hv => hy ?_
        rcases hv with rfl | hv
        · exact .inr (.single hab)
        · exact .inr (.tail hv hab)
      · exact absurd (.inl rfl) hy
  have h₁ : WellFounded R₁ := ⟨fun x => by
    induction x using hR.induction with
    | _ x ih =>
      refine ⟨_, fun a hab => ?_⟩
      rcases hab with hab | ⟨_, hs⟩
      · exact ih a hab
      · obtain ⟨hne, hn⟩ := hS a hs
        exact hfree a fun hv => hv.elim hne hn⟩
  exact Subrelation.wf (fun {a b} hab => hR' a b hab) (InvImage.wf h h₁)

/-- 前提が閉じている。どの子の前提とする要件も、成果物に取り込まれているか、子のどれかが提案している。
どの子が待つリファクタリングも、取り込まれているか、子のどれかである。明示した外部の根はここでは問わない。 -/
def Task.Plan.PrerequisitesClosed (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop) : Prop :=
  (∀ c ∈ i.children, ∀ r ∈ c.task.prerequisites, r ∈ a.spec.requirements ∨ ∃ c' ∈ i.children, r ∈ c'.requirements) ∧
    ∀ c ∈ i.children, ∀ w ∈ c.waitsFor, w.task.Refactoring → refactoringMerged w ∨ w ∈ i.children

/-- 子の順番に循環がなく、前提が閉じていれば、進められる。内部の前提が足りない子は、まだ済んでいない前の子を持つので、
順番をさかのぼると、循環がないかぎり、内部の前提がそろった子に行き着く。 -/
theorem Task.Plan.progressingAt_of_acyclic {i : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (hw : i.Acyclic) (hp : i.PrerequisitesClosed a merged) : i.ProgressingAt a merged recorded := by
  rintro ⟨c, hc, hnd⟩
  induction c using hw.induction with
  | _ c ih =>
    by_cases hb : c.InternallyBlockedAt a merged
    · rcases hb with ⟨r, hr, hra⟩ | ⟨w, hwc, hwr, hwm⟩
      · rcases hp.1 c hc r hr with hin | ⟨c', hc', hrc'⟩
        · exact absurd hin hra
        · exact ih c' ⟨hc', hc, .inl ⟨r, hr, hrc'⟩⟩ hc' fun hd => hra (hd.1 r hrc')
      · rcases hp.2 c hc w hwc hwr with hm | hwi
        · exact absurd hm hwm
        · exact ih w ⟨hwi, hc, .inr ⟨hwr, hwc⟩⟩ hwi fun hd => hwm ((Task.doneAt_iff_of_refactoring hwr).mp hd)
    · exact ⟨c, hc, hnd, hb⟩

/-- 健全な計画。子が親の要件を覆い、今の成果物で進められる。子の順番は、子の前提とする要件から導ける（`Task.Plan.Precedes`）。
子の PR のマージや計画の書き換えで成果物や計画が変わっても、保たれるべき条件である。 -/
def Task.Plan.HealthyAt (i : Task.Plan) (a : Artifact) (refactoringMerged : Task.Plan → Prop)
    (recorded : Task → Artifact → Prop := fun _ _ => False) : Prop :=
  i.Covered ∧ i.ProgressingAt a refactoringMerged recorded

/-- 健全な計画で、子がどれも詰め終わった leaf で、外部の根がすべて済んでいれば、済んでいない子があるかぎり、仕掛り可能な子がある。 -/
theorem Task.Plan.HealthyAt.exists_startable {i : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop} {recorded : Task → Artifact → Prop}
    (h : i.HealthyAt a merged recorded)
    (hl : ∀ c ∈ i.children, c.Leaf) (hr : ∀ c ∈ i.children, c.task.changeRequest.Refined)
    (he : ∀ c ∈ i.children, c.ExternalDone a merged recorded)
    (hu : ∃ c ∈ i.children, ¬c.DoneAt a merged recorded) : ∃ c ∈ i.children, c.StartableAt a merged recorded := by
  obtain ⟨c, hc, hd, hb⟩ := h.2 hu
  exact ⟨c, hc, startableAt_of_externalDone hd (hl c hc) (hr c hc) hb (he c hc)⟩

end Knowledge.Development
