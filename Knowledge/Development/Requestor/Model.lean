import Knowledge.Development.ProjectManager.Model
import Knowledge.Development.Task.Resplit
import Knowledge.Development.Task.Reconsider

/-! # Requestor のモデル

Requestor は、Issue の書き手。PR の書き手が開発者で、読者が承認者であるのと並んで、Issue の書き手が Requestor で、
読者が実装する人（開発者）と承認者である。Requestor は、なぜ（要求の価値）を持ち、要件を書き、詰め、分解する。
マージや Issue の書き換えのたびに、Issue の構造が健全かを確かめて書き直し、取りかかれる Issue をキックし続ける。 -/

namespace Knowledge.Development

open Knowledge.Documentation (Content)

/-! ## 流れ

Issue の構造の健全さや振り返りを確かめるのは、プロジェクトマネージャー（`ProjectManager`）である。
Requestor は、仕事が流れるように、取りかかれる Issue をキックし、手当てを求められたら Issue を直す。 -/

/-- 取りかかれる。開いていて、仕掛り可能で、応える PR がまだ開いていない。 -/
def Repository.Ready (s : Repository) (i : Issue) : Prop :=
  s.OpenIssue i ∧ i.StartableAt s.artifact s.RefactoringMerged ∧ ¬∃ p, s.OpenPullRequest p ∧ p.issue? = some i

/-- 流れている。済んでいない Issue が残っていれば、取りかかれる Issue か、開いている PR がある。仕事が止まっていない。 -/
def Repository.Flowing (s : Repository) : Prop :=
  (∃ i, s.OpenIssue i ∧ ¬i.DoneAt s.artifact s.RefactoringMerged) → (∃ i, s.Ready i) ∨ ∃ p, s.OpenPullRequest p

/-- 作業可能でない理由。開いていて、済んでおらず、leaf で、応える PR もない Issue が、取りかかれないなら、
詰め終わっていないか、Blocked かのどちらか。 -/
theorem Repository.not_ready_cases (s : Repository) {i : Issue} (ho : s.OpenIssue i)
    (hd : ¬i.DoneAt s.artifact s.RefactoringMerged) (hl : i.Leaf)
    (hp : ¬∃ p, s.OpenPullRequest p ∧ p.issue? = some i)
    (hn : ¬s.Ready i) : ¬i.Refined ∨ i.BlockedAt s.artifact s.RefactoringMerged := by
  by_cases hr : i.Refined
  · by_cases hb : i.BlockedAt s.artifact s.RefactoringMerged
    · exact .inr hb
    · exact absurd ⟨ho, ⟨hd, hl, hr, hb⟩, hp⟩ hn
  · exact .inl hr

/-! ## 手当て

作業可能でない Issue への手当てと、本文が Issue を表さない Issue への手当て。どれも Issue の書き換えか、Issue を足すことか、
Issue の本文の書き直しで、実装や PR には手を入れない。 -/

/-- 指定した leaf に外部の根を待たせる。親に埋め込まれた計画も同時に書き換える。 -/
noncomputable def Task.Plan.deferTo (q R p : Task.Plan) : Task.Plan :=
  open Classical in
  { p with children := p.children.map (Task.Plan.deferTo q R)
           externalRoots := if p = q then R :: p.externalRoots else p.externalRoots }
decreasing_by
  rename_i c hc
  have h := List.sizeOf_lt_of_mem hc
  cases p; simp at h ⊢; omega

noncomputable def Issue.deferTo (q R p : Issue) : Issue :=
  ⟨q.taskPlan.deferTo R.taskPlan p.taskPlan⟩

/-- 手当て。 -/
inductive Requestor.Remedy where
  | defer (q R : Issue) -- leaf q に別の木の根 R を待たせる
  | split (i : Issue) (cs : List Issue)                  -- 分解する：大きすぎる Issue を、子に分ける
  | refine (i : Issue) (cr : Task.ChangeRequest)     -- 詰める：詰め終わっていない Issue の変更要件を詰める
  | prerequisite (j : Issue)                             -- 前提の Issue を立てる：誰も提案していない前提を提案する
  | rewrite (i j : Issue)                                -- そのほかの書き換え（親から要件を外すなど）
  | describe (i : Issue) (c : Content)                   -- 本文を書き直す：本文を Issue に合わせる（書き換えたり足したりした Issue を含む）

/-- 木から外れた。親 Issue `i` の元の子のうち新しい子 `cs` に残らなかったもの（外れた子）か、その子孫で、
手当ての前のリポジトリ `s` でまだ解決されていないもの。割り直し（済んでいない親への分解）で生まれる。
leaf への最初の分解では、元の子がないので生まれない。解決されたものは、閉じなくても開いた Issue ではないので含めない。 -/
def Repository.Detached (s : Repository) (i : Issue) (cs : List Issue) (k : Issue) : Prop :=
  (∃ d ∈ i.children, d ∉ cs ∧ (k = d ∨ k.Descends d)) ∧ ¬s.Resolved k

/-- まだ求められている。リポジトリ `t` の開いた Issue `P` が `k` を子に持ち、`P` が外れていない（`detached` でない）か、
`P` 自身がまだ求められている。外れた Issue でも、別の開いた親から子をたどって届けば、その親はまだ子を求めている。
最小のものとして定めるので、外れた Issue どうしが互いを求めているだけでは、求められていることにならない。 -/
inductive Repository.Wanted (t : Repository) (detached : Issue → Prop) : Issue → Prop
  | root {P k : Issue} : t.OpenIssue P → ¬detached P → k ∈ P.children → Repository.Wanted t detached k   -- 外れていない開いた親の子
  | chain {P k : Issue} : t.OpenIssue P → Repository.Wanted t detached P → k ∈ P.children →
      Repository.Wanted t detached k                                                                      -- まだ求められている開いた親の子

/-- Issue を閉じたリポジトリ。`drop` を満たす Issue を、リポジトリの Issue から外す。
Issue の状態はリポジトリから導くので、もう誰も求めない Issue を閉じるには、リポジトリの Issue から外すしかない。
外さなければ、親のない開いた Issue として残り、引き受け手を待つ仕事と見分けがつかない。 -/
noncomputable def Repository.close (s : Repository) (drop : Issue → Prop) : Repository :=
  open Classical in
  { s with issues := s.issues.filter fun k => !decide (drop k) }

/-- 閉じる前の割り直し。子 `cs` を足し、親 Issue `i` の子を `cs` に書き換えたリポジトリ。何を閉じるかは、ここで決める。 -/
noncomputable def Repository.splitUnclosed (s : Repository) (i : Issue) (cs : List Issue) : Repository :=
  (cs.foldl Repository.addIssue s).rewrite i ⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩

/-- 割り直しで閉じる。木から外れ（`Repository.Detached`）、閉じる前の割り直し（`Repository.splitUnclosed`）で、
まだ求められていない（`Repository.Wanted`）。「どの開いた Issue の子でもない」を閉じたあとのリポジトリで決めようとすると、
ある Issue を閉じるかが、その親を閉じるかによるので、決め方が循環する。そこで、閉じる前のリポジトリで、外れていない開いた Issue から
子をたどって届くかで決める。閉じたあとで読んでも同じになる（`Repository.wanted_iff_remedy_split`）。 -/
def Repository.Orphaned (s : Repository) (i : Issue) (cs : List Issue) (k : Issue) : Prop :=
  s.Detached i cs k ∧ ¬(s.splitUnclosed i cs).Wanted (s.Detached i cs) k

/-- 手当てを当てたリポジトリ。分解では、子の Issue も足し、割り直しで木から外れ、もう求められていない Issue（`Repository.Orphaned`）を閉じる。
閉じることを、独立の手当てにせず分解に含めるのは、どの Issue でも閉じられる手当てがあると、開いている Issue をすべて閉じれば
仕事が流れている（`Repository.Flowing`）が空に成り立ち、務め（`Requestor.Keeps`）がただで果たせてしまうため。
閉じるのは、分解で子から外したものと、その子孫に限る。 -/
noncomputable def Repository.remedy (s : Repository) : Requestor.Remedy → Repository
  | .defer q R => { s with issues := s.issues.map (q.deferTo R) }
  | .split i cs => (s.splitUnclosed i cs).close (s.Orphaned i cs)
  | .refine i cr => s.rewrite i ⟨{ i.taskPlan with task := { i.task with kind := .change cr } }⟩
  | .prerequisite j => s.addIssue j
  | .rewrite i j => s.rewrite i j
  | .describe i c => s.describe i c

/-- 手当てを、順に当てたリポジトリ。 -/
noncomputable def Repository.remedyAll (s : Repository) : List Requestor.Remedy → Repository
  | [] => s
  | r :: rs => (s.remedy r).remedyAll rs

/-- 分解した Issue は、子を持てば、もう leaf ではない。その子に取りかかる。 -/
theorem Requestor.split_not_leaf (i : Issue) {cs : List Issue} (h : cs ≠ []) :
    ¬(⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩ : Issue).Leaf := by
  simpa [Issue.Leaf, Task.Plan.Leaf] using h

/-! ## Requestor -/

/-- Requestor。Issue の書き手で、なぜ（要求の価値）を持つ。Issue を書き、取りかかれる Issue をキックし続ける。
Issue の構造を確かめるのはプロジェクトマネージャーで、Requestor は、手当てを求められたら Issue を直す。
開発者（PR を書き、費用を持つ）や承認者（PR を受け入れるかを判断する）と違い、PR ではなく Issue を相手にする。 -/
structure Requestor where
  kicked : Repository → Issue → Prop  -- その状態で、Issue をキックしている（誰かに取りかかるよう促している）

/-- 務めを果たしている。仕事が流れていて、取りかかれる Issue をどれもキックしている。 -/
def Requestor.Keeps (rq : Requestor) (s : Repository) : Prop :=
  s.Flowing ∧ ∀ i, s.Ready i → rq.kicked s i

/-- 手当てを求められたら、直す。リポジトリが一歩変わり、プロジェクトマネージャー `pm` に手当てを求められたら、
手当て（分解する・詰める・前提の Issue を立てる・書き換える・本文を書き直す）だけで、Requestor が受け持つ決まりをどれも満たし、
務めを果たしている状態に戻す。取りかかれる Issue がなくなれば、手当てで作り出す。 -/
def Requestor.Responds (rq : Requestor) (pm : ProjectManager) : Prop :=
  ∀ s t, Repository.Step s t → pm.asked t .requestor →
    ∃ rs, (∀ n ∈ pm.norms, n.owner = .requestor → n.Holds (t.remedyAll rs)) ∧ rq.Keeps (t.remedyAll rs)

/-! ## 割り直し

割り方が下手な親 Issue への手当て。新しい手当ては作らず、分解の手当て（`Requestor.Remedy.split`）を、
すでに子を持ち、済んでいない親 Issue に当てたものとして読む。子を書き換えるだけで、親の要件は変えない。 -/

/-- 割り直す。`i` はリポジトリ `s` の、子を持ち済んでいない親 Issue で、子を `cs` に書き換えた計画が、
今の成果物で `i` の計画の割り直し（`Task.Plan.Resplit`）である。親の要件を保ち、健全で、済んだ子を残し、取り返しのつかなさと割り方の費用を辞書式に悪くしない。 -/
def Requestor.Resplits (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (s : Repository)
    (i : Issue) (cs : List Issue) : Prop :=
  i ∈ s.issues ∧ i.children ≠ [] ∧ ¬i.DoneAt s.artifact s.RefactoringMerged ∧
    i.taskPlan.Resplit c automated upper s.artifact (fun p => s.RefactoringMerged ⟨p⟩)
      { i.taskPlan with children := cs.map Issue.taskPlan }

/-- Issue だけを変えても、解決されたかは変わらない。解決は、main に届いたブランチの履歴と親のブランチの対応から求め、Issue の並びによらないため（`Repository.resolved_congr`）。 -/
theorem Repository.resolved_with_issues (s : Repository) (is : List Issue) (k : Issue) :
    ({ s with issues := is } : Repository).Resolved k ↔ s.Resolved k :=
  Repository.resolved_congr (s := { s with issues := is }) (t := s) rfl rfl rfl k

/-- 閉じる前の割り直しは、Issue の並びだけを変える。子を足し、`i` を書き換える。 -/
theorem Repository.splitUnclosed_eq (s : Repository) (i : Issue) (cs : List Issue) :
    s.splitUnclosed i cs = { s with issues :=
      (open Classical in (s.issues ++ cs).map fun k => if k = i then
        (⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩ : Issue) else k) } := by
  have hfold : ∀ (t : Repository) (ks : List Issue),
      (ks.foldl Repository.addIssue t) = { t with issues := t.issues ++ ks } := by
    intro t ks
    induction ks generalizing t with
    | nil => simp
    | cons k ks ih => simp [List.foldl, ih, Repository.addIssue]
  simp only [Repository.splitUnclosed, Repository.rewrite, hfold]

/-- 分解の手当ては、Issue の並びだけを変える。閉じたあとの Issue は、子を足して書き換えた Issue のうち、閉じるものでないもの。 -/
theorem Repository.remedy_split_eq (s : Repository) (i : Issue) (cs : List Issue) :
    s.remedy (.split i cs) = { s with issues :=
      (open Classical in ((s.issues ++ cs).map fun k => if k = i then
        (⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩ : Issue) else k).filter
        fun k => !decide (s.Orphaned i cs k)) } := by
  simp only [Repository.remedy, Repository.close]
  rw [Repository.splitUnclosed_eq]

/-- 割り直したあとに残る Issue は、閉じる前の割り直しにあり、閉じるものでないもの。 -/
theorem Repository.mem_remedy_split_iff (s : Repository) (i : Issue) (cs : List Issue) (k : Issue) :
    k ∈ (s.remedy (.split i cs)).issues ↔ k ∈ (s.splitUnclosed i cs).issues ∧ ¬s.Orphaned i cs k := by
  simp [Repository.remedy, Repository.close]

/-- 割り直したあとに開いている Issue は、閉じる前の割り直しで開いていて、閉じるものでないもの。
解決は Issue の並びによらないため（`Repository.resolved_with_issues`）。 -/
theorem Repository.openIssue_remedy_split_iff (s : Repository) (i : Issue) (cs : List Issue) (k : Issue) :
    (s.remedy (.split i cs)).OpenIssue k ↔ (s.splitUnclosed i cs).OpenIssue k ∧ ¬s.Orphaned i cs k := by
  have hr : (s.remedy (.split i cs)).Resolved k ↔ (s.splitUnclosed i cs).Resolved k :=
    Repository.resolved_with_issues (s.splitUnclosed i cs) _ k
  rw [Repository.OpenIssue, Repository.OpenIssue, Repository.mem_remedy_split_iff, hr]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- まだ求められているかは、閉じたあとで読んでも同じ。閉じる前の割り直しでまだ求められていることと、
割り直したあとの開いた Issue の子であることは同じである。そのため、閉じ方は、閉じたあとのリポジトリの言葉で言える。 -/
theorem Repository.wanted_iff_remedy_split (s : Repository) (i : Issue) (cs : List Issue) (k : Issue) :
    (s.splitUnclosed i cs).Wanted (s.Detached i cs) k ↔
      ∃ P, (s.remedy (.split i cs)).OpenIssue P ∧ k ∈ P.children := by
  constructor
  · intro h
    cases h with
    | root ho hd hk =>
      exact ⟨_, (Repository.openIssue_remedy_split_iff s i cs _).mpr ⟨ho, fun hc => hd hc.1⟩, hk⟩
    | chain ho hw hk =>
      exact ⟨_, (Repository.openIssue_remedy_split_iff s i cs _).mpr ⟨ho, fun hc => hc.2 hw⟩, hk⟩
  · rintro ⟨P, hP, hk⟩
    obtain ⟨ho, hn⟩ := (Repository.openIssue_remedy_split_iff s i cs P).mp hP
    by_cases hd : s.Detached i cs P
    · exact .chain ho (Classical.not_not.mp fun hw => hn ⟨hd, hw⟩) hk
    · exact .root ho hd hk

/-- 割り直したあと、木から外れた Issue（外れた子と、その子孫）が開いていれば、割り直したあとの開いた Issue の子である。
つまり、どの開いた Issue の子でもない外れた Issue は、開いた Issue として残らない。 -/
theorem Repository.not_openIssue_remedy_split (s : Repository) {i k : Issue} {cs : List Issue}
    (hd : s.Detached i cs k) (ho : (s.remedy (.split i cs)).OpenIssue k) :
    ∃ P, (s.remedy (.split i cs)).OpenIssue P ∧ k ∈ P.children := by
  obtain ⟨_, hn⟩ := (Repository.openIssue_remedy_split_iff s i cs k).mp ho
  exact (Repository.wanted_iff_remedy_split s i cs k).mp (Classical.not_not.mp fun hw => hn ⟨hd, hw⟩)

/-- 割り直したあとの開いた Issue の子は、閉じられない。外れた子やその子孫でも、別の開いた親が子として求めていれば残る。 -/
theorem Repository.mem_remedy_split_of_parent (s : Repository) {i k P : Issue} {cs : List Issue}
    (hk : k ∈ (s.splitUnclosed i cs).issues) (hP : (s.remedy (.split i cs)).OpenIssue P) (hc : k ∈ P.children) :
    k ∈ (s.remedy (.split i cs)).issues :=
  (Repository.mem_remedy_split_iff s i cs k).mpr
    ⟨hk, fun h => h.2 ((Repository.wanted_iff_remedy_split s i cs k).mpr ⟨P, hP, hc⟩)⟩

/-- 分解したあとも、Issue の構造は健全である。元の構造が健全で、子を書き換えた計画が今の成果物で健全で、足す子のうち、
子を持ち済んでいないものが健全であれば成り立つ。Issue を足し、書き換え、閉じるだけでは、成果物も、取り込まれたリファクタリングも変わらないため。 -/
theorem Repository.healthy_remedy_split {s : Repository} {i : Issue} {cs : List Issue} (hs : s.Healthy)
    (hh : ({ i.taskPlan with children := cs.map Issue.taskPlan } : Task.Plan).HealthyAt s.artifact
      (fun p => s.RefactoringMerged ⟨p⟩))
    (hc : ∀ k ∈ cs, k.children ≠ [] → ¬k.DoneAt s.artifact s.RefactoringMerged →
      k.HealthyAt s.artifact s.RefactoringMerged) :
    (s.remedy (.split i cs)).Healthy := by
  rw [Repository.remedy_split_eq]
  intro k hk
  change k.children ≠ [] → ¬k.DoneAt s.artifact s.RefactoringMerged → k.HealthyAt s.artifact s.RefactoringMerged
  simp only [List.mem_filter, List.mem_map, List.mem_append] at hk
  obtain ⟨⟨k0, hk0, rfl⟩, _⟩ := hk
  by_cases he : k0 = i
  · simp only [he, ite_true]
    intro _ _
    exact hh
  · simp only [he, ite_false]
    rcases hk0 with hk0 | hk0
    · exact hs k0 hk0
    · exact hc k0 hk0

/-- 割り直したあとも、Issue の構造は健全である。元の構造が健全で、足す子のうち、子を持ち済んでいないものが健全であれば成り立つ。
割り直した計画は健全だからである（`Task.Plan.Resplit`）。 -/
theorem Repository.healthy_remedy_resplit {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {s : Repository} {i : Issue} {cs : List Issue} (hs : s.Healthy) (h : Requestor.Resplits c automated upper s i cs)
    (hc : ∀ k ∈ cs, k.children ≠ [] → ¬k.DoneAt s.artifact s.RefactoringMerged →
      k.HealthyAt s.artifact s.RefactoringMerged) :
    (s.remedy (.split i cs)).Healthy :=
  Repository.healthy_remedy_split hs h.2.2.2.1.2 hc

/-! ## 作業領域が重なる Issue を待たせる

作業領域が重なる開いた Issue の組（`Repository.OverlapOrdered`）への手当て。一方を待たせるように計画を書き換える。
- 同じ親の中：親 Issue を分解し直し（`Requestor.Remedy.split`）、子の一方 `q` を、もう一方 `p` の後に来るように置き換える。
  `p` が提案する要件を `q` の前提に足す（`Task.Plan.after`）か、`p` がリファクタリングなら、`q` に `p` を待たせる（`Task.Plan.waitOn`）。
  要件を提案しない変更の子は、どちらの形でも待てないので、ここでは扱わない。
- 木が違うとき：`q` に `p` の木の根を待たせる（`Requestor.Remedy.defer`）。
どちらも、Issue の構造の健全さ（`Repository.Healthy`）を崩さず、待つ順番に循環を生まない。ここで示すのは、組一つの手当てである。 -/

/-- 作業の種類が同じで、リファクタリングでない計画からの「先に済んでいなければならない」は、同じである。
「先に済んでいなければならない」は、元の側では、提案する要件と、リファクタリングかだけによるため。 -/
theorem Task.Plan.precedes_of_kind {x x' b : Task.Plan} (hk : x'.task.kind = x.task.kind) (hx : ¬x.task.Refactoring)
    (h : x'.Precedes b) : x.Precedes b := by
  have hreq : x'.task.requirements = x.task.requirements := by simp [Task.requirements, Task.changeRequest, hk]
  rcases h with ⟨s, hs, hs'⟩ | ⟨hr, _⟩
  · exact .inl ⟨s, hs, hreq ▸ hs'⟩
  · obtain ⟨j, hj⟩ := hr
    exact absurd ⟨j, hk ▸ hj⟩ hx

/-- 作業の種類と子が同じ計画は、健全さも同じである。健全さは、要件の葉と、子だけによるため。 -/
theorem Task.Plan.healthyAt_of_kind {q q' : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (hk : q'.task.kind = q.task.kind) (hc : q'.children = q.children) (h : q.HealthyAt a merged) :
    q'.HealthyAt a merged := by
  obtain ⟨hcov, hprog⟩ := h
  have hat : q'.atoms = q.atoms := by simp [Task.Plan.atoms, Task.changeRequest, hk]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [hat] at hx
    rw [hc]
    exact hcov x hx
  · unfold Task.Plan.ProgressingAt
    rw [hc]
    exact hprog

section replace

variable {i q q' : Task.Plan}

open Classical in
private theorem mem_replace {x : Task.Plan} (hq : q ∈ i.children) (hx : x ∈ (i.replace q q').children) :
    (if x = q' then q else x) ∈ i.children := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  by_cases hyq : y = q
  · subst hyq; simp [hy]
  · simp only [hyq, ite_false]
    split
    · exact hq
    · exact hy

open Classical in
private theorem mem_replace_of_ne {x : Task.Plan} (hx : x ∈ (i.replace q q').children) (hne : x ≠ q') :
    x ∈ i.children := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  by_cases hyq : y = q
  · simp [hyq] at hne
  · simpa [hyq] using hy

open Classical in
private theorem mem_replace_of_mem {x : Task.Plan} (hx : x ∈ i.children) :
    (if x = q then q' else x) ∈ (i.replace q q').children :=
  List.mem_map_of_mem hx

open Classical in
private theorem kind_replace (hk : q'.task.kind = q.task.kind) (x : Task.Plan) :
    (if x = q then q' else x).task.kind = x.task.kind := by
  split
  · subst_vars; exact hk
  · rfl

/-- 子を置き換えても、子の順番に循環を生まない。置き換える子 `q` がリファクタリングでなく、置き換えた子 `q'` の作業の種類が同じで、
`q'` を待つ子は、もともと `q` を待つか、`q` の後に来ない別の子なら成り立つ。新しい待ちは、`q` の後に来ない子から `q` への待ちだけになるため
（`Task.Plan.wellFounded_of_waits_added`）。 -/
theorem Task.Plan.acyclic_replace (ha : i.Acyclic) (hq : q ∈ i.children) (hk : q'.task.kind = q.task.kind)
    (hqr : ¬q.task.Refactoring)
    (hnew : ∀ x ∈ i.children, x.Precedes q' → x.Precedes q ∨ (x ≠ q ∧ ¬i.Ordered q x)) :
    (i.replace q q').Acyclic := by
  classical
  let h : Task.Plan → Task.Plan := fun x => if x = q' then q else x
  have hsrc : ∀ x b, x.Precedes b → (h x).Precedes b := fun x b hx => by
    simp only [h]; split
    · subst_vars; exact Task.Plan.precedes_of_kind hk hqr hx
    · exact hx
  refine Task.Plan.wellFounded_of_waits_added ha h (v := q) (S := fun x => x ≠ q ∧ ¬i.Ordered q x)
    (fun _ hx => hx) fun a b ⟨hav, hbv, hab⟩ => ?_
  have ham := mem_replace hq hav
  by_cases hb : b = q'
  · subst hb
    have hhb : h b = q := ite_eq_left rfl
    rw [hhb]
    rcases hnew _ ham (hsrc a _ hab) with hp | hs
    · exact .inl ⟨ham, hq, hp⟩
    · exact .inr ⟨rfl, hs⟩
  · have hhb : h b = b := ite_eq_right hb
    rw [hhb]
    exact .inl ⟨ham, mem_replace_of_ne hbv hb, hsrc a b hab⟩

/-- 子を置き換えても、前提が閉じたまま。`q'` の前提は、`q` の前提か子の提案する要件で、`q'` が待つものは、`q` が待つものか子である。 -/
theorem Task.Plan.prerequisitesClosed_replace {a : Artifact} {merged : Task.Plan → Prop}
    (hc : i.PrerequisitesClosed a merged) (hq : q ∈ i.children) (hk : q'.task.kind = q.task.kind)
    (hqr : ¬q.task.Refactoring)
    (hpre : ∀ s ∈ q'.task.prerequisites, s ∈ q.task.prerequisites ∨ ∃ c ∈ i.children, s ∈ c.requirements)
    (hw : ∀ w ∈ q'.waitsFor, w ∈ q.waitsFor ∨ w ∈ i.children) :
    (i.replace q q').PrerequisitesClosed a merged := by
  classical
  have hreq : ∀ c ∈ i.children, ∀ s ∈ c.requirements, ∃ c' ∈ (i.replace q q').children, s ∈ c'.requirements :=
    fun c hc s hs => ⟨_, mem_replace_of_mem hc, by
      have : (if c = q then q' else c).requirements = c.requirements := by
        simp [Task.Plan.requirements, Task.requirements, Task.changeRequest, kind_replace hk c]
      exact this ▸ hs⟩
  have hwm : ∀ w ∈ i.children, w.task.Refactoring → w ∈ (i.replace q q').children := fun w hw hr => by
    have hne : w ≠ q := fun e => hqr (e ▸ hr)
    simp only [Task.Plan.replace]; exact List.mem_map.mpr ⟨w, hw, ite_eq_right hne⟩
  refine ⟨fun c' hc' s hs => ?_, fun c' hc' w hwc hwr => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
    by_cases hyq : y = q
    · simp only [hyq, ite_true] at hs
      rcases hpre s hs with hs | ⟨c, hc', hsc⟩
      · rcases hc.1 q hq s hs with ha | ⟨c, hc', hsc⟩
        · exact .inl ha
        · exact .inr (hreq c hc' s hsc)
      · exact .inr (hreq c hc' s hsc)
    · simp only [hyq, ite_false] at hs
      rcases hc.1 y hy s hs with ha | ⟨c, hc', hsc⟩
      · exact .inl ha
      · exact .inr (hreq c hc' s hsc)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc'
    by_cases hyq : y = q
    · simp only [hyq, ite_true] at hwc
      rcases hw w hwc with hwc | hwi
      · rcases hc.2 q hq w hwc hwr with hm | hwi
        · exact .inl hm
        · exact .inr (hwm w hwi hwr)
      · exact .inr (hwm w hwi hwr)
    · simp only [hyq, ite_false] at hwc
      rcases hc.2 y hy w hwc hwr with hm | hwi
      · exact .inl hm
      · exact .inr (hwm w hwi hwr)

/-- 子を置き換えても、子は親の要件を覆ったまま。`q'` の要件の葉は、`q` と同じであるため。 -/
theorem Task.Plan.covered_replace (hc : i.Covered) (hk : q'.task.kind = q.task.kind) : (i.replace q q').Covered := by
  classical
  intro x hx
  obtain ⟨c, hc', hxc⟩ := hc x hx
  refine ⟨_, mem_replace_of_mem hc', ?_⟩
  have : (if c = q then q' else c).atoms = c.atoms := by
    simp [Task.Plan.atoms, Task.changeRequest, kind_replace hk c]
  exact this ▸ hxc

/-- 子を置き換えた計画は、元の計画の子の順番に循環がなく、前提が閉じ、子が親の要件を覆っていれば、健全である。 -/
theorem Task.Plan.healthyAt_replace {a : Artifact} {merged : Task.Plan → Prop} (ha : i.Acyclic)
    (hc : i.PrerequisitesClosed a merged) (hcov : i.Covered) (hq : q ∈ i.children) (hk : q'.task.kind = q.task.kind)
    (hqr : ¬q.task.Refactoring)
    (hnew : ∀ x ∈ i.children, x.Precedes q' → x.Precedes q ∨ (x ≠ q ∧ ¬i.Ordered q x))
    (hpre : ∀ s ∈ q'.task.prerequisites, s ∈ q.task.prerequisites ∨ ∃ c ∈ i.children, s ∈ c.requirements)
    (hw : ∀ w ∈ q'.waitsFor, w ∈ q.waitsFor ∨ w ∈ i.children) :
    (i.replace q q').HealthyAt a merged :=
  ⟨Task.Plan.covered_replace hcov hk,
    Task.Plan.progressingAt_of_acyclic (Task.Plan.acyclic_replace ha hq hk hqr hnew)
      (Task.Plan.prerequisitesClosed_replace hc hq hk hqr hpre hw)⟩

end replace

/-- 前提とする要件を足しても、子の順番に循環を生まない。足す要件 `r` を提案する子が、どれも `q` でなく、`q` の後に来なければ成り立つ。 -/
theorem Task.Plan.acyclic_replace_after {i q : Task.Plan} {r : Requirement} (ha : i.Acyclic) (hq : q ∈ i.children)
    (hqr : ¬q.task.Refactoring) (hr : ∀ x ∈ i.children, r ∈ x.requirements → x ≠ q ∧ ¬i.Ordered q x) :
    (i.replace q (q.after r)).Acyclic := by
  refine Task.Plan.acyclic_replace ha hq rfl hqr fun x hx h => ?_
  rcases h with ⟨s, hs, hsx⟩ | ⟨h1, h2⟩
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact .inr (hr x hx hsx)
    · exact .inl (.inl ⟨s, hs, hsx⟩)
  · exact .inl (.inr ⟨h1, h2⟩)

/-- 前提とする要件を足した計画は、健全である。元の計画の子の順番に循環がなく、前提が閉じ、子が親の要件を覆い、
足す要件 `r` を子 `p` が提案し、`r` を提案する子が、どれも `q` でなく、`q` の後に来なければ成り立つ。 -/
theorem Task.Plan.healthyAt_replace_after {i p q : Task.Plan} {r : Requirement} {a : Artifact}
    {merged : Task.Plan → Prop} (ha : i.Acyclic) (hc : i.PrerequisitesClosed a merged) (hcov : i.Covered)
    (hp : p ∈ i.children) (hq : q ∈ i.children) (hqr : ¬q.task.Refactoring) (hrp : r ∈ p.requirements)
    (hr : ∀ x ∈ i.children, r ∈ x.requirements → x ≠ q ∧ ¬i.Ordered q x) :
    (i.replace q (q.after r)).HealthyAt a merged := by
  refine Task.Plan.healthyAt_replace ha hc hcov hq rfl hqr (fun x hx h => ?_) (fun s hs => ?_) (fun w hw => .inl hw)
  · rcases h with ⟨s, hs, hsx⟩ | ⟨h1, h2⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inr (hr x hx hsx)
      · exact .inl (.inl ⟨s, hs, hsx⟩)
    · exact .inl (.inr ⟨h1, h2⟩)
  · rcases List.mem_cons.mp hs with rfl | hs
    · exact .inr ⟨p, hp, hrp⟩
    · exact .inl hs

/-- 前提とする要件を足すと、`q` は `p` の後に来る。作業領域が重なっていた組は、もう並行しない。 -/
theorem Task.Plan.ordered_replace_after {i p q : Task.Plan} {r : Requirement} (hp : p ∈ i.children)
    (hq : q ∈ i.children) (hne : p ≠ q) (hrp : r ∈ p.requirements) :
    (i.replace q (q.after r)).Ordered p (q.after r) := by
  classical
  refine .single ⟨?_, ?_, .inl ⟨r, List.mem_cons_self, hrp⟩⟩
  · simp only [Task.Plan.replace]; exact List.mem_map.mpr ⟨p, hp, ite_eq_right hne⟩
  · simp only [Task.Plan.replace]; exact List.mem_map.mpr ⟨q, hq, ite_eq_left rfl⟩

/-- リファクタリングを待たせても、子の順番に循環を生まない。待たせるリファクタリング `p` が子で、`q` でなく、`q` の後に来なければ成り立つ。 -/
theorem Task.Plan.acyclic_replace_waitOn {i p q : Task.Plan} (ha : i.Acyclic) (hq : q ∈ i.children)
    (hqr : ¬q.task.Refactoring) (hpq : p ≠ q ∧ ¬i.Ordered q p) :
    (i.replace q (p.waitOn q)).Acyclic := by
  refine Task.Plan.acyclic_replace ha hq rfl hqr fun x _ h => ?_
  rcases h with h | ⟨h1, h2⟩
  · exact .inl (.inl h)
  · rcases List.mem_cons.mp h2 with rfl | h2
    · exact .inr hpq
    · exact .inl (.inr ⟨h1, h2⟩)

/-- リファクタリングを待たせた計画は、健全である。元の計画の子の順番に循環がなく、前提が閉じ、子が親の要件を覆い、
待たせるリファクタリング `p` が子で、`q` でなく、`q` の後に来なければ成り立つ。 -/
theorem Task.Plan.healthyAt_replace_waitOn {i p q : Task.Plan} {a : Artifact} {merged : Task.Plan → Prop}
    (ha : i.Acyclic) (hc : i.PrerequisitesClosed a merged) (hcov : i.Covered) (hp : p ∈ i.children)
    (hq : q ∈ i.children) (hqr : ¬q.task.Refactoring) (hpq : p ≠ q ∧ ¬i.Ordered q p) :
    (i.replace q (p.waitOn q)).HealthyAt a merged := by
  refine Task.Plan.healthyAt_replace ha hc hcov hq rfl hqr (fun x _ h => ?_) (fun s hs => .inl hs) (fun w hw => ?_)
  · rcases h with h | ⟨h1, h2⟩
    · exact .inl (.inl h)
    · rcases List.mem_cons.mp h2 with rfl | h2
      · exact .inr hpq
      · exact .inl (.inr ⟨h1, h2⟩)
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact .inr hp
    · exact .inl hw

/-- リファクタリングを待たせると、`q` は `p` の後に来る。作業領域が重なっていた組は、もう並行しない。 -/
theorem Task.Plan.ordered_replace_waitOn {i p q : Task.Plan} (hp : p ∈ i.children) (hq : q ∈ i.children)
    (hne : p ≠ q) (hpr : p.task.Refactoring) :
    (i.replace q (p.waitOn q)).Ordered p (p.waitOn q) := by
  classical
  refine .single ⟨?_, ?_, .inr ⟨hpr, List.mem_cons_self⟩⟩
  · simp only [Task.Plan.replace]; exact List.mem_map.mpr ⟨p, hp, ite_eq_right hne⟩
  · simp only [Task.Plan.replace]; exact List.mem_map.mpr ⟨q, hq, ite_eq_left rfl⟩

/-- 同じ親の中で待たせても、Issue の構造は健全である。親 Issue `P` の子 `q` を、作業の種類と子が同じ `q'` に置き換えて分解し直す。
元の構造が健全で、置き換えた計画が健全で、`P` の子のうち、子を持ち済んでいないものが健全であれば成り立つ。 -/
theorem Repository.healthy_remedy_replace {s : Repository} {P : Issue} {q q' : Task.Plan} (hs : s.Healthy)
    (hq : q ∈ P.taskPlan.children) (hk : q'.task.kind = q.task.kind) (hcq : q'.children = q.children)
    (hqr : ¬q.task.Refactoring)
    (hh : (P.taskPlan.replace q q').HealthyAt s.artifact (fun p => s.RefactoringMerged ⟨p⟩))
    (hc : ∀ k ∈ P.children, k.children ≠ [] → ¬k.DoneAt s.artifact s.RefactoringMerged →
      k.HealthyAt s.artifact s.RefactoringMerged) :
    (s.remedy (.split P ((P.taskPlan.replace q q').children.map Issue.mk))).Healthy := by
  classical
  refine Repository.healthy_remedy_split hs ?_ fun k hk' hkc hkd => ?_
  · have : ((P.taskPlan.replace q q').children.map Issue.mk).map Issue.taskPlan = (P.taskPlan.replace q q').children := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact hh
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxP : (⟨x⟩ : Issue) ∈ P.children := List.mem_map_of_mem hx
    by_cases hxq : x = q
    · subst hxq
      simp only [ite_true] at hkc hkd ⊢
      have hreq : q'.task.requirements = x.task.requirements := by
        simp [Task.requirements, Task.changeRequest, hk]
      have hkc' : (⟨x⟩ : Issue).children ≠ [] := by
        simpa [Issue.children, hcq] using hkc
      have hkd' : ¬(⟨x⟩ : Issue).DoneAt s.artifact s.RefactoringMerged := fun hd =>
        hkd ⟨hreq ▸ hd.1, fun hr => absurd (by obtain ⟨j, hj⟩ := hr; exact ⟨j, hk ▸ hj⟩) hqr,
          fun ⟨j, hj⟩ => hd.2.2 ⟨j, hk ▸ hj⟩⟩
      exact Task.Plan.healthyAt_of_kind hk hcq (hc _ hxP hkc' hkd')
    · simp only [hxq, ite_false] at hkc hkd ⊢
      exact hc _ hxP hkc hkd

/-- 同じ親の中で、作業領域が重なる並行な子の一方に前提を足して待たせる手当ては、作業領域が重なる開いた Issue を待たせる決まり
（`Repository.OverlapOrdered`、条件の段）を取り戻す分解の手当てで、同じ親の健全な割り方（`Task.Plan.SplitRival`）に書き換え、
済んだ子を残し、割り方の費用は真に下がる（`Task.Plan.splitCost_replace_after_lt`）。待たせた子は先の子の上に積まれるので、
中の巻き込み（`Task.Plan.innerReach`）は増えうる。条件の段の規則を取り戻す手当ては、程度で比べる割り直し（`Task.Plan.Resplit`）より先に立つので、
割り直しの規則（取り返しのつかなさを増やさない）には縛られない。 -/
theorem Requestor.splits_replace_after {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {s : Repository} {P : Issue} {p q : Task.Plan} {r : Requirement}
    (hh : (P.taskPlan.replace q (q.after r)).HealthyAt s.artifact (fun x => s.RefactoringMerged ⟨x⟩))
    (hqd : ¬q.DoneAt s.artifact (fun x => s.RefactoringMerged ⟨x⟩))
    (hs : List.Sublist [p, q] P.taskPlan.children ∨ List.Sublist [q, p] P.taskPlan.children)
    (hc : P.taskPlan.Conflicts p q) (hrp : r ∈ p.requirements) (hqr : ¬q.task.Refactoring) (hjus : 0 < c.justify) :
    P.taskPlan.SplitRival s.artifact (fun x => s.RefactoringMerged ⟨x⟩) (P.taskPlan.replace q (q.after r)) ∧
      (∀ x ∈ P.taskPlan.children, x.DoneAt s.artifact (fun x => s.RefactoringMerged ⟨x⟩) →
        x ∈ (P.taskPlan.replace q (q.after r)).children) ∧
      (P.taskPlan.replace q (q.after r)).splitCost c automated upper s.artifact <
        P.taskPlan.splitCost c automated upper s.artifact :=
  ⟨⟨rfl, hh⟩, Task.Plan.replace_done_mem hqd,
    Task.Plan.splitCost_replace_after_lt c automated upper s.artifact hs hc hrp hqr hjus⟩

/-! ### 根どうしで待たせる -/

/-- 根どうしの順番に循環がない。根どうしの「先に済んでいなければならない」をたどっても、同じ根に戻らない。
二つの木が互いに相手の根を待つと、どちらの根の親の PR も `main` に入れなくなるため。 -/
def Repository.RootsAcyclic (s : Repository) : Prop :=
  WellFounded s.RootPrecedes

/-- 木をまたぐ順番が整礎なら、根だけをたどる順番も整礎である。 -/
theorem Repository.WaitsAcyclic.rootsAcyclic {s : Repository} (h : s.WaitsAcyclic) : s.RootsAcyclic :=
  Subrelation.wf (fun {a b} hab => Or.inr (Or.inr (Or.inl ⟨a, b, hab, rfl, rfl⟩)))
    (InvImage.wf (fun i : Issue => i.taskPlan.waitKey) h)

/-- 根を書き換えても、Issue の構造は健全である。書き換えた Issue `R'` の作業の種類と子が `R` と同じで、`R` がリファクタリングでなければ成り立つ。
健全さは、子を持つ Issue の子と要件の葉と済んだかだけにより、前提にはよらないため。 -/
theorem Repository.healthy_remedy_rewrite {s : Repository} {R R' : Issue} (hs : s.Healthy)
    (hk : R'.taskPlan.task.kind = R.taskPlan.task.kind) (hc : R'.taskPlan.children = R.taskPlan.children)
    (hr : ¬R.Refactoring) :
    (s.remedy (.rewrite R R')).Healthy := by
  classical
  intro k hk'
  change k.children ≠ [] → ¬k.DoneAt s.artifact s.RefactoringMerged → k.HealthyAt s.artifact s.RefactoringMerged
  obtain ⟨k0, hk0, rfl⟩ := List.mem_map.mp hk'
  by_cases he : k0 = R
  · subst he
    simp only [ite_true]
    intro hkc hkd
    have hreq : R'.taskPlan.task.requirements = k0.taskPlan.task.requirements := by
      simp [Task.requirements, Task.changeRequest, hk]
    have hkc' : k0.children ≠ [] := by simpa [Issue.children, hc] using hkc
    have hkd' : ¬k0.DoneAt s.artifact s.RefactoringMerged := fun hd =>
      hkd ⟨hreq ▸ hd.1, fun h => absurd (by obtain ⟨j, hj⟩ := h; exact ⟨j, hk ▸ hj⟩) hr,
        fun ⟨j, hj⟩ => hd.2.2 ⟨j, hk ▸ hj⟩⟩
    exact Task.Plan.healthyAt_of_kind hk hc (hs k0 hk0 hkc' hkd')
  · simp only [he, ite_false]
    exact hs k0 hk0

/-- 前提とする要件を足した根。 -/
def Issue.after (R : Issue) (r : Requirement) : Issue :=
  ⟨R.taskPlan.after r⟩

open Classical in
private theorem isRoot_rewrite_after {s : Repository} {R : Issue} {r : Requirement} (hR : s.IsRoot R) {x : Issue}
    (hx : (s.remedy (.rewrite R (R.after r))).IsRoot x) : s.IsRoot (if x = R.after r then R else x) := by
  obtain ⟨hxm, hxn⟩ := hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hxm
  have hch : ∀ P ∈ s.issues, (if P = R then R.after r else P).children = P.children := fun P _ => by
    split
    · subst_vars; rfl
    · rfl
  have hnot : ∀ P ∈ s.issues, (if k = R then R.after r else k) ∉ P.children := fun P hP => by
    rw [← hch P hP]
    exact hxn _ (List.mem_map_of_mem hP)
  by_cases hkR : k = R
  · subst hkR
    simp only [ite_true]
    exact hR
  · simp only [hkR, ite_false] at hnot ⊢
    split
    · exact hR
    · exact ⟨hk, hnot⟩

/-- 根どうしで待たせても、根どうしの順番に循環を生まない。根 `R` の前提に要件 `r` を足す。`R` がリファクタリングでなく、
`r` を提案する根が、どれも `R` でなく、`R` の後に来なければ成り立つ。違反している組は、どちらの向きにも順番をたどれないので、
相手の根だけが `r` を提案するなら、これを満たす。 -/
theorem Repository.rootsAcyclic_rewrite_after {s : Repository} {R : Issue} {r : Requirement} (ha : s.RootsAcyclic)
    (hR : s.IsRoot R) (hrf : ¬R.Refactoring)
    (hr : ∀ x, s.IsRoot x → r ∈ x.taskPlan.requirements → x ≠ R ∧ ¬s.RootOrdered R x) :
    (s.remedy (.rewrite R (R.after r))).RootsAcyclic := by
  classical
  let h : Issue → Issue := fun x => if x = R.after r then R else x
  refine Task.Plan.wellFounded_of_waits_added ha h (v := R) (S := fun x => x ≠ R ∧ ¬s.RootOrdered R x)
    (fun _ hx => hx) fun a b ⟨har, hbr, hab⟩ => ?_
  have ha' := isRoot_rewrite_after hR har
  have hb' := isRoot_rewrite_after hR hbr
  have hsrc : (h a).taskPlan.Precedes b.taskPlan := by
    simp only [h]; split
    · subst_vars; exact Task.Plan.precedes_of_kind (x' := (R.after r).taskPlan) rfl hrf hab
    · exact hab
  by_cases hb : b = R.after r
  · subst hb
    have hhb : h (R.after r) = R := ite_eq_left rfl
    rw [hhb]
    rcases hsrc with ⟨s', hs, hsx⟩ | ⟨h1, h2⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact .inr ⟨rfl, hr _ ha' hsx⟩
      · exact .inl ⟨ha', hR, .inl ⟨s', hs, hsx⟩⟩
    · exact .inl ⟨ha', hR, .inr ⟨h1, h2⟩⟩
  · have hhb : h b = b := ite_eq_right hb
    rw [hhb]
    have hb'' : s.IsRoot b := by simpa [hb] using hb'
    exact .inl ⟨ha', hb'', by simpa [hhb] using hsrc⟩

/-- 根どうしで待たせると、根 `R` は根 `Q` の後に来る。`Q` が提案する要件 `r` を、`R` の前提に足す。
足した根がリポジトリのどの Issue の子でもなければ、書き換えたあとも根である。 -/
theorem Repository.rootOrdered_rewrite_after {s : Repository} {Q R : Issue} {r : Requirement} (hQ : s.IsRoot Q)
    (hR : s.IsRoot R) (hne : Q ≠ R) (hrq : r ∈ Q.taskPlan.requirements)
    (hfresh : ∀ P ∈ s.issues, R.after r ∉ P.children) :
    (s.remedy (.rewrite R (R.after r))).RootOrdered Q (R.after r) := by
  classical
  have hch : ∀ P ∈ s.issues, (if P = R then R.after r else P).children = P.children := fun P _ => by
    split
    · subst_vars; rfl
    · rfl
  have hnot : ∀ x, (∀ P ∈ s.issues, x ∉ P.children) →
      ∀ P' ∈ (s.remedy (.rewrite R (R.after r))).issues, x ∉ P'.children := fun x hx P' hP' => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
    rw [hch P hP]
    exact hx P hP
  have hQm : Q ∈ (s.remedy (.rewrite R (R.after r))).issues := by
    simp only [Repository.remedy, Repository.rewrite]; exact List.mem_map.mpr ⟨Q, hQ.1, ite_eq_right hne⟩
  have hRm : R.after r ∈ (s.remedy (.rewrite R (R.after r))).issues := by
    simp only [Repository.remedy, Repository.rewrite]; exact List.mem_map.mpr ⟨R, hR.1, ite_eq_left rfl⟩
  exact .single ⟨⟨hQm, hnot Q hQ.2⟩, ⟨hRm, hnot _ hfresh⟩, .inl ⟨r, List.mem_cons_self, hrq⟩⟩


/-! ### leaf に別の木の根を待たせる -/

section external

open Classical

variable {q R p : Issue} {s : Repository}

@[simp] theorem Task.Plan.waitKey_deferTo (q R p : Task.Plan) :
    (q.deferTo R p).waitKey = p.waitKey := by
  rw [Task.Plan.deferTo, Task.Plan.waitKey, Task.Plan.waitKey]
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => Task.Plan.waitKey_deferTo q R c
termination_by sizeOf p
decreasing_by
  rename_i c hc
  have h := List.sizeOf_lt_of_mem hc
  cases p; simp at h ⊢; omega

theorem Issue.children_deferTo (q R p : Issue) :
    (q.deferTo R p).children = p.children.map (q.deferTo R) := by
  simp only [Issue.children, Issue.deferTo, List.map_map, Function.comp_def]
  rw [Task.Plan.deferTo]
  simp [List.map_map, Function.comp_def]

/-- マージ記録を計画そのもので引くリファクタリングは、親も子も書き換えない。
登録された leaf `q` 自身がリファクタリングなら、待ちを足すと計画が変わるため、この条件を満たせない。 -/
def Repository.PreservesRefactorings (s : Repository) (q R : Issue) : Prop :=
  ∀ P ∈ s.issues, ∀ i : Issue, i = P ∨ i ∈ P.children → i.Refactoring → q.deferTo R i = i

private theorem done_defer {i : Task.Plan} {a : Artifact} {m : Task.Plan → Prop}
    (hf : i.task.Refactoring → q.deferTo R ⟨i⟩ = ⟨i⟩) :
    (q.taskPlan.deferTo R.taskPlan i).DoneAt a m ↔ i.DoneAt a m := by
  by_cases hr : i.task.Refactoring
  · rw [show q.taskPlan.deferTo R.taskPlan i = i from congrArg Issue.taskPlan (hf hr)]
  · rw [Task.Plan.deferTo]
    simp [Task.Plan.DoneAt, Task.DoneAt, hr]

/-- 外部待ちは内部の前提も、親を覆う要件も変えない。 -/
theorem Repository.healthy_defer (hs : s.Healthy) (hf : s.PreservesRefactorings q R) :
    (s.remedy (.defer q R)).Healthy := by
  intro k hk
  obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hk
  intro hc hd
  have hc' : P.children ≠ [] := fun he => hc (by rw [Issue.children_deferTo, he]; rfl)
  let m := fun i : Task.Plan => s.RefactoringMerged ⟨i⟩
  have hdone := done_defer (a := s.artifact) (m := m) (i := P.taskPlan) (hf P hP P (.inl rfl))
  have h := hs P hP hc' (fun h => hd (hdone.mpr h))
  have child : ∀ i ∈ P.taskPlan.children,
      (q.taskPlan.deferTo R.taskPlan i).DoneAt s.artifact m ↔ i.DoneAt s.artifact m :=
    fun i hi => done_defer (hf P hP ⟨i⟩ (.inr (List.mem_map_of_mem hi)))
  change (q.taskPlan.deferTo R.taskPlan P.taskPlan).HealthyAt s.artifact m
  rw [Task.Plan.deferTo]
  constructor
  · intro x hx
    obtain ⟨c,hc,hx⟩ := h.1 x hx
    refine ⟨_, List.mem_map_of_mem hc, ?_⟩
    rw [Task.Plan.deferTo]
    exact hx
  · rintro ⟨c,hc,hd⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,hjd,hjb⟩ := h.2 ⟨i,hi,fun h => hd ((child i hi).mpr h)⟩
    refine ⟨_, List.mem_map_of_mem hj, fun h => hjd ((child j hj).mp h), ?_⟩
    rw [Task.Plan.deferTo]
    exact hjb

private theorem original_root (hp : (s.remedy (.defer q R)).IsRoot (q.deferTo R p))
    (hm : p ∈ s.issues) : s.IsRoot p := by
  refine ⟨hm, fun P hP hc => hp.2 (q.deferTo R P) (List.mem_map_of_mem hP) ?_⟩
  rw [Issue.children_deferTo]
  exact List.mem_map_of_mem hc

/-- リファクタリングの記録を変えない書き換えでは、内部の順番を新しく作らない。 -/
private theorem original_precedes {a b : Issue}
    (hf : a.Refactoring → q.deferTo R a = a)
    (h : (q.deferTo R a).taskPlan.Precedes (q.deferTo R b).taskPlan) :
    a.taskPlan.Precedes b.taskPlan := by
  unfold Issue.deferTo at h
  rw [Task.Plan.deferTo, Task.Plan.deferTo] at h
  rcases h with h | ⟨hr, hw⟩
  · exact .inl h
  · have he := congrArg Issue.taskPlan (hf hr)
    unfold Issue.deferTo at he
    rw [Task.Plan.deferTo] at he
    exact .inr ⟨hr, he ▸ hw⟩

private theorem original_descends {i j : Issue} (h : i.Descends j) :
    ∀ P, j = q.deferTo R P → ∃ c, c.Descends P ∧ i = q.deferTo R c := by
  induction h with
  | child hc =>
    intro P heq
    rw [heq, Issue.children_deferTo] at hc
    obtain ⟨c, hm, he⟩ := List.mem_map.mp hc
    exact ⟨c, .child hm, he.symm⟩
  | trans hc _ ih =>
    intro P he
    obtain ⟨m, hd, hm⟩ := ih P he
    rw [hm, Issue.children_deferTo] at hc
    obtain ⟨c, hmem, heq⟩ := List.mem_map.mp hc
    exact ⟨c, .trans hmem hd, heq.symm⟩

/-- 根から leaf への一辺だけを足す。逆向きにたどれなければ循環を生まない。 -/
theorem Repository.waitsAcyclic_defer (ha : s.WaitsAcyclic)
    (hf : s.PreservesRefactorings q R)
    (hne : R.taskPlan.waitKey ≠ q.taskPlan.waitKey)
    (hn : ¬Relation.TransGen s.WaitStep q.taskPlan.waitKey R.taskPlan.waitKey) :
    (s.remedy (.defer q R)).WaitsAcyclic := by
  refine Task.Plan.wellFounded_of_waits_added ha id (v := q.taskPlan.waitKey)
    (S := fun x => x = R.taskPlan.waitKey) (by rintro _ rfl; exact ⟨hne, hn⟩) ?_
  intro x y h
  simp only [id_eq]
  rcases h with ⟨P,hP,c,hc,rfl,rfl⟩ | ⟨P,hP,a,ha,b,hb,h,rfl,rfl⟩ |
    ⟨a,b,⟨har,hbr,h⟩,rfl,rfl⟩ | ⟨b,hb,a,ha,rfl,rfl⟩
  · obtain ⟨P,hmP,rfl⟩ := List.mem_map.mp hP
    obtain ⟨c,hmc,rfl⟩ := original_descends (q := q) (R := R) hc P rfl
    simp only [Issue.deferTo, Task.Plan.waitKey_deferTo]
    exact .inl (.inl ⟨P,hmP,c,hmc,rfl,rfl⟩)
  · obtain ⟨P,hmP,rfl⟩ := List.mem_map.mp hP
    rw [Issue.children_deferTo] at ha hb
    obtain ⟨a,hma,rfl⟩ := List.mem_map.mp ha
    obtain ⟨b,hmb,rfl⟩ := List.mem_map.mp hb
    simp only [Issue.deferTo, Task.Plan.waitKey_deferTo]
    exact .inl (.inr (.inl ⟨P,hmP,a,hma,b,hmb,original_precedes (hf P hmP a (.inr hma)) h,rfl,rfl⟩))
  · obtain ⟨a,hma,rfl⟩ := List.mem_map.mp har.1
    obtain ⟨b,hmb,rfl⟩ := List.mem_map.mp hbr.1
    simp only [Issue.deferTo, Task.Plan.waitKey_deferTo]
    exact .inl (.inr (.inr (.inl ⟨a,b,⟨original_root har hma,original_root hbr hmb,
      original_precedes (hf a hma a (.inl rfl)) h⟩,rfl,rfl⟩)))
  · obtain ⟨b,hmb,rfl⟩ := List.mem_map.mp hb
    simp only [Issue.deferTo, Task.Plan.waitKey_deferTo]
    unfold Issue.deferTo at ha
    rw [Task.Plan.deferTo] at ha
    have old : a ∈ b.taskPlan.externalRoots → s.WaitStep a.waitKey b.taskPlan.waitKey :=
      fun hw => .inr (.inr (.inr ⟨b,hmb,a,hw,rfl,rfl⟩))
    by_cases he : b.taskPlan = q.taskPlan
    · simp only [ite_eq_left he, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact .inr ⟨congrArg Task.Plan.waitKey he,rfl⟩
      · exact .inl (old ha)
    · simp only [ite_eq_right he] at ha
      exact .inl (old ha)

private theorem descends_defer {i P : Issue} (h : i.Descends P) :
    (q.deferTo R i).Descends (q.deferTo R P) := by
  induction h with
  | child hc =>
    apply Issue.Descends.child
    rw [Issue.children_deferTo]
    exact List.mem_map_of_mem hc
  | trans hc _ ih =>
    refine .trans ?_ ih
    rw [Issue.children_deferTo]
    exact List.mem_map_of_mem hc

/-- 書き換えで根と別の子が同一視されなければ、元の木の根は書き換えた木の根になる。 -/
private theorem root_defer {i P : Issue} (h : s.Root i P)
    (hf : ∀ k ∈ s.issues, ∀ c ∈ k.children, c.taskPlan.waitKey ≠ P.taskPlan.waitKey) :
    (s.remedy (.defer q R)).Root (q.deferTo R i) (q.deferTo R P) := by
  refine ⟨⟨List.mem_map_of_mem h.1.1, ?_⟩, h.2.imp (congrArg (q.deferTo R)) descends_defer⟩
  intro k hk hc
  obtain ⟨K,hK,rfl⟩ := List.mem_map.mp hk
  rw [Issue.children_deferTo] at hc
  obtain ⟨c,hm,he⟩ := List.mem_map.mp hc
  apply hf K hK c hm
  simpa only [Issue.deferTo, Task.Plan.waitKey_deferTo] using
    congrArg (fun x : Issue => x.taskPlan.waitKey) he

/-- 別の木で、相手の根を変えずに leaf を待たせると、その組は重なりの決まりを満たす。 -/
theorem Repository.waitsFor_defer {i P : Issue} (hq : s.Root q P) (hi : s.Root i R)
    (hne : P.taskPlan.waitKey ≠ R.taskPlan.waitKey) (hr : q.deferTo R R = R)
    (hp : ∀ k ∈ s.issues, ∀ c ∈ k.children, c.taskPlan.waitKey ≠ P.taskPlan.waitKey)
    (hf : ∀ k ∈ s.issues, ∀ c ∈ k.children, c.taskPlan.waitKey ≠ R.taskPlan.waitKey) :
    (s.remedy (.defer q R)).WaitsFor (q.deferTo R q) (q.deferTo R i) := by
  refine .inr ⟨_, _, root_defer hq hp, root_defer hi hf, ?_, ?_⟩
  · intro he
    apply hne
    simpa only [Issue.deferTo, Task.Plan.waitKey_deferTo] using
      congrArg (fun x : Issue => x.taskPlan.waitKey) he
  · rw [hr]
    refine ⟨R.taskPlan, ?_, rfl, fun _ => rfl⟩
    unfold Issue.deferTo
    rw [Task.Plan.deferTo]
    simp

end external

end Knowledge.Development
