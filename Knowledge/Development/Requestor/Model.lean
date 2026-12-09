import Knowledge.Development.ProjectManager.Model
import Knowledge.Development.Split.Model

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

/-- 手当て。 -/
inductive Requestor.Remedy where
  | split (i : Issue) (cs : List Issue)                  -- 分解する：大きすぎる Issue を、子に分ける
  | refine (i : Issue) (cr : Artifact.ChangeRequest)     -- 詰める：詰め終わっていない Issue の変更要件を詰める
  | prerequisite (j : Issue)                             -- 前提の Issue を立てる：誰も提案していない前提を提案する
  | rewrite (i j : Issue)                                -- そのほかの書き換え（親から要件を外すなど）
  | describe (i : Issue) (c : Content)                   -- 本文を書き直す：本文を Issue に合わせる（書き換えたり足したりした Issue を含む）

/-- 子孫。`k` は `j` の子か、`j` の子孫の子である。関数で木をたどらず、述語の最小のものとして定めるので、止まることを示す必要がない。
計画（`Task.Plan`）は有限の木で、子は親より構造的に小さいので、子孫は有限で、Issue は自分の子孫にならない。 -/
inductive Issue.Descends : Issue → Issue → Prop
  | child {k j : Issue} : k ∈ j.children → Issue.Descends k j                          -- 子
  | trans {k m j : Issue} : k ∈ m.children → Issue.Descends m j → Issue.Descends k j  -- 子孫の子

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
今の成果物で `i` の計画の割り直し（`Task.Plan.Resplit`）である。親の要件を保ち、健全で、済んだ子を残し、割り方の費用を大きくしない。 -/
def Requestor.Resplits (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (s : Repository)
    (i : Issue) (cs : List Issue) : Prop :=
  i ∈ s.issues ∧ i.children ≠ [] ∧ ¬i.DoneAt s.artifact s.RefactoringMerged ∧
    i.taskPlan.Resplit c automated upper s.artifact (fun p => s.RefactoringMerged ⟨p⟩)
      { i.taskPlan with children := cs.map Issue.taskPlan }

/-- Issue だけを変えても、解決されたかは変わらない。解決は、main の履歴と親のブランチの対応から求め、Issue の並びによらないため。 -/
theorem Repository.resolved_with_issues (s : Repository) (is : List Issue) (k : Issue) :
    ({ s with issues := is } : Repository).Resolved k ↔ s.Resolved k := by
  constructor
  · intro h
    induction h with
    | change h => exact .change h
    | parent hm hi ha => exact .parent hm hi ha
    | unpaired hc hn _ ih => exact .unpaired hc hn ih
  · intro h
    induction h with
    | change h => exact .change h
    | parent hm hi ha => exact .parent hm hi ha
    | unpaired hc hn _ ih => exact .unpaired hc hn ih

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

/-- 割り直したあとも、Issue の構造は健全である。元の構造が健全で、足す子のうち、子を持ち済んでいないものが健全であれば成り立つ。
Issue を足し、書き換え、閉じるだけでは、成果物も、取り込まれたリファクタリングも変わらないため。 -/
theorem Repository.healthy_remedy_resplit {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {s : Repository} {i : Issue} {cs : List Issue} (hs : s.Healthy) (h : Requestor.Resplits c automated upper s i cs)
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
    exact h.2.2.2.1.2
  · simp only [he, ite_false]
    rcases hk0 with hk0 | hk0
    · exact hs k0 hk0
    · exact hc k0 hk0

end Knowledge.Development
