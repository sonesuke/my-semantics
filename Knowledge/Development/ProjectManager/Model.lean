import Knowledge.Development.PullRequest.Parent

/-! # Project Manager のモデル

開発には、PR を書く開発者と、PR を受け入れるかを判断する承認者のほかに、Issue の構造を保つ役割がいる。
Project Manager は、マージや Issue の書き換えのたびに、Issue の構造が健全かを確かめて直し、仕掛り可能な仕事をキックし続ける。 -/

namespace Knowledge.Development

/-! ## 確かめる時点

リポジトリが変わるとき。Project Manager は、そのたびに Issue の構造を確かめる。 -/

/-- Issue を書き換えたリポジトリ。`i` を `j` に置き換える。 -/
noncomputable def Repository.rewrite (s : Repository) (i j : Issue) : Repository :=
  open Classical in
  { s with issues := s.issues.map fun k => if k = i then j else k }

/-- Issue の書き換えを、順に当てたリポジトリ。 -/
noncomputable def Repository.rewriteAll (s : Repository) : List (Issue × Issue) → Repository
  | [] => s
  | (i, j) :: rs => (s.rewrite i j).rewriteAll rs

/-- リポジトリが変わる一歩。確かめる時点になる。 -/
inductive Repository.Step : Repository → Repository → Prop
  | merge (s : Repository) (p : PullRequest.Approved) :
      Repository.Step s { s with merged := s.merged ++ [p] }  -- PR のマージ（範囲を変えた PR を含む）
  | rewrite (s : Repository) (i j : Issue) :
      Repository.Step s (s.rewrite i j)                       -- Issue の書き換え

/-! ## 確かめること -/

/-- Issue の構造が健全。済んでいない親 Issue は、どれも今の成果物で良い親 Issue である。 -/
def Repository.Healthy (s : Repository) : Prop :=
  ∀ i ∈ s.issues, i.children ≠ [] → ¬i.DoneAt s.artifact → i.HealthyAt s.artifact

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
  s.OpenIssue i ∧ i.StartableAt s.artifact ∧ ¬∃ p, s.OpenPullRequest p ∧ p.issue = i

/-- 振り返った。main で済んだ親 Issue のブランチには、どれも親の PR がある。親の PR は、子と承認された PR の表と、
取りこぼしの行き先を持つので、子を持つ Issue は、振り返りなしには閉じない。 -/
def Repository.Retrospected (s : Repository) : Prop :=
  ∀ b ∈ s.branches, b.issue.DoneAt s.artifact → ∃ pp : ParentPullRequest, pp.branch = b

/-! ## Project Manager -/

/-- Project Manager。Issue の構造を健全に保ち、仕掛り可能な仕事をキックし続ける役割。
開発者（PR を書き、費用を持つ）や承認者（PR を受け入れるかを判断する）と違い、PR ではなく Issue の構造を相手にする。 -/
structure ProjectManager where
  kicked : Repository → Issue → Prop  -- その状態で、Issue をキックしている（誰かに取りかかるよう促している）

/-- 務めを果たしている。Issue の構造が健全で、範囲を変えてマージされた PR の引き受けなかった要件に行き先があり、
済んだ親 Issue は振り返っていて、取りかかれる Issue をどれもキックしている。 -/
def ProjectManager.Keeps (pm : ProjectManager) (s : Repository) : Prop :=
  s.Healthy ∧ (∀ p, s.Merged p → p.Rescoped → s.Rehomed p) ∧ s.Retrospected ∧ ∀ i, s.Ready i → pm.kicked s i

/-- 確かめる時点ごとに、務めを取り戻す。リポジトリが一歩変わったら、Issue の書き換えだけで、務めを果たしている状態に戻す。 -/
def ProjectManager.Responds (pm : ProjectManager) : Prop :=
  ∀ s t, Repository.Step s t → pm.Keeps s → ∃ rs, pm.Keeps (t.rewriteAll rs)

end Knowledge.Development
