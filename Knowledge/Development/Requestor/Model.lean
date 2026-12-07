import Knowledge.Development.Repository.Model

/-! # Requestor のモデル

Requestor は、Issue の書き手。PR の書き手が開発者で、読者が承認者であるのと並んで、Issue の書き手が Requestor で、
読者が実装する人（開発者）と承認者である。Requestor は、なぜ（要求の価値）を持ち、要件を書き、詰め、分解する。
マージや Issue の書き換えのたびに、Issue の構造が健全かを確かめて書き直し、取りかかれる Issue をキックし続ける。 -/

namespace Knowledge.Development

/-! ## 確かめる時点

リポジトリが変わるとき。Requestor は、そのたびに Issue の構造を確かめる。 -/

/-- Issue を書き換えたリポジトリ。`i` を `j` に置き換える。 -/
noncomputable def Repository.rewrite (s : Repository) (i j : Issue) : Repository :=
  open Classical in
  { s with issues := s.issues.map fun k => if k = i then j else k }

/-- Issue を足したリポジトリ。 -/
def Repository.addIssue (s : Repository) (i : Issue) : Repository :=
  { s with issues := s.issues ++ [i] }

/-- リポジトリが変わる一歩。確かめる時点になる。 -/
inductive Repository.Step : Repository → Repository → Prop
  | approve (s : Repository) (a : AnyPullRequest.Approved) :
      Repository.Step s (s.execute a)                         -- PR の承認と実行（取り込み・破棄。範囲を変えた PR を含む）
  | rewrite (s : Repository) (i j : Issue) :
      Repository.Step s (s.rewrite i j)                       -- Issue の書き換え

/-! ## 確かめること -/

/-- Issue の構造が健全。済んでいない親 Issue は、どれも今の成果物で良い親 Issue である。 -/
def Repository.Healthy (s : Repository) : Prop :=
  ∀ i ∈ s.issues, i.children ≠ [] → ¬i.DoneAt s.artifact s.RefactoringMerged →
    i.HealthyAt s.artifact s.RefactoringMerged

/-- 引き受けなかった要件に、行き先がある。PR が応えた Issue の親で、引き受けなかった要件のうち親の要件であるものは、
開いている子が引き受けている。行き先を作るには、別の子に移すか、親から外す（親の要件でなくなれば、行き先は要らない）。 -/
def Repository.Rehomed (s : Repository) (p : PullRequest) : Prop :=
  ∀ P ∈ s.issues, p.issue ∈ P.children → ∀ q ∈ p.uncoveredAtoms, q ∈ P.atoms →
    ∃ c ∈ P.children, s.OpenIssue c ∧ q ∈ c.atoms

/-- 範囲を変えていない PR には、引き受けなかった要件がないので、行き先は要らない。 -/
theorem Repository.rehomed_of_not_rescoped (s : Repository) {p : PullRequest} (h : ¬p.Rescoped) :
    s.Rehomed p := by
  intro P _ _ q hq
  rw [(p.uncovered_added_nil h).1] at hq
  cases hq

/-- 取りかかれる。開いていて、仕掛り可能で、応える PR がまだ開いていない。 -/
def Repository.Ready (s : Repository) (i : Issue) : Prop :=
  s.OpenIssue i ∧ i.StartableAt s.artifact s.RefactoringMerged ∧ ¬∃ p, s.OpenPullRequest p ∧ p.issue? = some i

/-- 振り返った。上へ取り込まれた短命の統合ブランチは、どれも親のブランチで、それに対応する親 Issue に応える親の PR で
上へ入った。親の PR は、子と承認された PR の表と、取りこぼしの行き先を持つので、子の PR を集めたブランチは、振り返りなしには上へ入らない。 -/
def Repository.Retrospected (s : Repository) : Prop :=
  ∀ b ∈ s.branches, b.role = .shortIntegration → .integrate ∈ b.history →
    ∃ pp : ParentPullRequest, s.Integrated (.parent pp) ∧ pp.source = b.name ∧ s.ParentBranch pp.issue b.name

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

作業可能でない Issue への手当て。どれも Issue の書き換えか、Issue を足すことで、実装や PR には手を入れない。 -/

/-- 手当て。 -/
inductive Requestor.Remedy where
  | split (i : Issue) (cs : List Issue)                  -- 分解する：大きすぎる Issue を、子に分ける
  | refine (i : Issue) (cr : Artifact.ChangeRequest)     -- 詰める：詰め終わっていない Issue の変更要件を詰める
  | prerequisite (j : Issue)                             -- 前提の Issue を立てる：誰も提案していない前提を提案する
  | rewrite (i j : Issue)                                -- そのほかの書き換え（親から要件を外すなど）

/-- 手当てを当てたリポジトリ。分解では、子の Issue も足す。 -/
noncomputable def Repository.remedy (s : Repository) : Requestor.Remedy → Repository
  | .split i cs => (cs.foldl Repository.addIssue s).rewrite i ⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩
  | .refine i cr => s.rewrite i ⟨{ i.taskPlan with task := { i.task with kind := .change cr } }⟩
  | .prerequisite j => s.addIssue j
  | .rewrite i j => s.rewrite i j

/-- 手当てを、順に当てたリポジトリ。 -/
noncomputable def Repository.remedyAll (s : Repository) : List Requestor.Remedy → Repository
  | [] => s
  | r :: rs => (s.remedy r).remedyAll rs

/-- 分解した Issue は、子を持てば、もう leaf ではない。その子に取りかかる。 -/
theorem Requestor.split_not_leaf (i : Issue) {cs : List Issue} (h : cs ≠ []) :
    ¬(⟨{ i.taskPlan with children := cs.map Issue.taskPlan }⟩ : Issue).Leaf := by
  simpa [Issue.Leaf, Task.Plan.Leaf] using h

/-! ## Requestor -/

/-- Requestor。Issue の書き手で、なぜ（要求の価値）を持つ。Issue を書き、構造を健全に保ち、取りかかれる Issue をキックし続ける。
開発者（PR を書き、費用を持つ）や承認者（PR を受け入れるかを判断する）と違い、PR ではなく Issue を相手にする。
キックと流れを見ることも、自分の要求を進めることなので、Requestor の務めに含める。 -/
structure Requestor where
  kicked : Repository → Issue → Prop  -- その状態で、Issue をキックしている（誰かに取りかかるよう促している）

/-- 務めを果たしている。Issue の構造が健全で、範囲を変えてマージされた PR の引き受けなかった要件に行き先があり、
済んだ親 Issue は振り返っていて、仕事が流れていて、取りかかれる Issue をどれもキックしている。 -/
def Requestor.Keeps (rq : Requestor) (s : Repository) : Prop :=
  s.Healthy ∧ (∀ p, s.Merged p → p.Rescoped → s.Rehomed p) ∧ s.Retrospected ∧ s.Flowing ∧
    ∀ i, s.Ready i → rq.kicked s i

/-- 確かめる時点ごとに、務めを取り戻す。リポジトリが一歩変わったら、手当て（分解する・詰める・前提の Issue を立てる・書き換える）
だけで、務めを果たしている状態に戻す。取りかかれる Issue がなくなれば、手当てで作り出す。 -/
def Requestor.Responds (rq : Requestor) : Prop :=
  ∀ s t, Repository.Step s t → rq.Keeps s → ∃ rs, rq.Keeps (t.remedyAll rs)

end Knowledge.Development
