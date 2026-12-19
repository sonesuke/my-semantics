import Knowledge.Development.Repository.Model
import Knowledge.Development.Repository.DeployApprover
import Knowledge.Development.PullRequest.Writer
import Knowledge.Development.Issue.Writer
import Knowledge.Development.Task.Resplit
import Knowledge.Development.Task.Reconsider

/-! # プロジェクトマネージャーのモデル

プロジェクトマネージャーは、リポジトリに正しい変更が入っているか、仕事が正しいプロセスで行われているかを見張る。
承認者が一つの PR をその時点で受け入れるかを判断するのに対し、プロジェクトマネージャーは、リポジトリが変わる一歩ごとに、
リポジトリについての決まりが保たれているかを確かめる。破れていれば自分では直さず、その決まりを受け持つ役割に手当てを求める。
取り込みもデプロイも、事前に止めるのは承認者の仕事で、プロジェクトマネージャーは事後に見つけて手当てを求める。
リリースの前には、デプロイを求める断面について品質保証の Issue が解決されておらず開いてもいないとき、
品質保証を始めるきっかけとして品質保証の Issue を立てる。品質保証の実施もマージもしない。
必要なルール（プロセスの決まりと設計ルール）を導入するのも、プロジェクトマネージャーである。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)
open Knowledge.Documentation (Content)

/-! ## 確かめる時点

リポジトリが変わるとき。Requestor は、そのたびに Issue の構造を確かめる。デプロイも、リポジトリの記録を変えるので、確かめる時点にする。
デプロイは、取り返しのつかなさが起きる地点そのもので、範囲を絞って出したか（`Repository.Staged`）は、デプロイでだけ破れるため。 -/

/-- Issue を書き換えたリポジトリ。`i` を `j` に置き換える。 -/
noncomputable def Repository.rewrite (s : Repository) (i j : Issue) : Repository :=
  open Classical in
  { s with issues := s.issues.map fun k => if k = i then j else k }

/-- Issue を足したリポジトリ。 -/
def Repository.addIssue (s : Repository) (i : Issue) : Repository :=
  { s with issues := s.issues ++ [i] }

/-- Issue の本文を書き直したリポジトリ。Issue `i` の本文の内容を `c` にする。Issue の書き換え（`Repository.rewrite`）と
Issue を足すこと（`Repository.addIssue`）は本文を変えないので、本文を Issue に合わせるのは、これで行う。
本文の書き直しは、リポジトリが変わる一歩（`Repository.Step`）にしない。Issue そのものは変わらないので、確かめる時点にする理由がない。 -/
noncomputable def Repository.describe (s : Repository) (i : Issue) (c : Content) : Repository :=
  open Classical in
  { s with issueContent := fun k => if k = i then c else s.issueContent k }

/-- リポジトリが変わる一歩。確かめる時点になる。 -/
inductive Repository.Step : Repository → Repository → Prop
  | approve (s : Repository) (a : AnyPullRequest.Approved) :
      Repository.Step s (s.execute a)                         -- PR の承認と実行（取り込み・破棄。範囲を変えた PR を含む）
  | rewrite (s : Repository) (i j : Issue) :
      Repository.Step s (s.rewrite i j)                       -- Issue の書き換え
  | deploy (s : Repository) (n k : Nat) (a : Repository.Deployment.Approval (s.deployRequest n k)) :
      Repository.Step s (s.deploy n k a)                      -- 承認されたデプロイ（幹の時点 `n` の断面を範囲 `k` に外に出す）

/-! ## 見張る決まり

決まりは、受け持ちと決まりの型のあとに、決まりの名前（`ProjectManager.Norm.x` の `x`）の順に並べる。決まりごとに、
それが問う述語と `ProjectManager.Norm.x` をまとめて置く。`ProjectManager.Norm.base` の並びと、手当てを求める定理も同じ順にする。
決まりを足す変更は、名前で決まる場所に行を足すだけで、ほかの決まりの行を書き換えない。 -/

/-- 決まりを受け持つ役割。決まりが破れたとき、手当てを求める相手。 -/
inductive ProjectManager.Owner where
  | requestor  -- Requestor：Issue の構造を直す
  | developer  -- 開発者：PR とソースを直す
  | approver   -- 承認者：PR とデプロイの承認の判断を正す
  deriving DecidableEq

/-- リポジトリの決まり。リポジトリの状態について成り立つべきことと、それを受け持つ役割。
設計ルール（`Rule`、ソースが従う決まり）と区別するため、決まり（norm）と呼ぶ。 -/
structure ProjectManager.Norm where
  Holds : Repository → Prop       -- その状態で、決まりが保たれている
  owner : ProjectManager.Owner    -- 破れたとき、手当てを求める相手

/-- 取り込まれた PR は、どれも CI が通っていた（承認者が受け持つ）。CI が実行中のまま、または失敗したまま取り込まない。 -/
def ProjectManager.Norm.ciPassed : ProjectManager.Norm :=
  ⟨fun s => ∀ p, s.Integrated p → ∀ ci, p.ci? = some ci → ci.Passed, .approver⟩

/-- 断面が、設計ルールに適合し続けている（開発者が受け持つ）。 -/
def ProjectManager.Norm.conforms : ProjectManager.Norm :=
  ⟨fun s => s.artifact.Conforms, .developer⟩

/-- Issue の構造が健全。済んでいない親 Issue は、どれも今の成果物で良い親 Issue である。 -/
def Repository.Healthy (s : Repository) : Prop :=
  ∀ i ∈ s.issues, i.children ≠ [] → ¬i.DoneAt s.artifact s.RefactoringMerged →
    i.HealthyAt s.artifact s.RefactoringMerged

/-- Issue の構造が健全である（Requestor が受け持つ）。 -/
def ProjectManager.Norm.healthy : ProjectManager.Norm :=
  ⟨Repository.Healthy, .requestor⟩

/-- 開いている leaf の Issue の本文は、どれもその Issue を表す（Requestor が受け持つ。Issue の書き手は Requestor）。
作業領域がないまま着手されると、先にリファクタリングを置いているか（`Issue.RefactoringFirst`）も、PR が作業領域の外に触れたか
（`PullRequest.OutOfWorkArea`）も問えないため。Issue を書き換えたあとや足したあとに本文が合わなければ、事後に見つけて手当てを求める。
親 Issue の本文は問わない。 -/
def ProjectManager.Norm.issueDescribes : ProjectManager.Norm :=
  ⟨fun s => ∀ i, s.OpenIssue i → i.Leaf → Issue.Leaf.Describes i (s.issueContent i), .requestor⟩

/-- 子孫。`k` は `j` の子か、`j` の子孫の子である。関数で木をたどらず、述語の最小のものとして定めるので、止まることを示す必要がない。
計画（`Task.Plan`）は有限の木で、子は親より構造的に小さいので、子孫は有限で、Issue は自分の子孫にならない。 -/
inductive Issue.Descends : Issue → Issue → Prop
  | child {k j : Issue} : k ∈ j.children → Issue.Descends k j                          -- 子
  | trans {k m j : Issue} : k ∈ m.children → Issue.Descends m j → Issue.Descends k j  -- 子孫の子

/-- 根。リポジトリの Issue で、リポジトリのどの Issue の子でもない。根の親 Issue の親のブランチは、`main` へ直に入る。 -/
def Repository.IsRoot (s : Repository) (R : Issue) : Prop :=
  R ∈ s.issues ∧ ∀ P ∈ s.issues, R ∉ P.children

/-- `R` は `i` の木の根。`i` は根 `R` そのものか、その子孫。子が共有されれば、根は一つとは限らない。 -/
def Repository.Root (s : Repository) (i R : Issue) : Prop :=
  s.IsRoot R ∧ (i = R ∨ i.Descends R)

/-- 根どうしの、先に済んでいなければならない順番（`Task.Plan.Precedes`）。 -/
def Repository.RootPrecedes (s : Repository) (a b : Issue) : Prop :=
  s.IsRoot a ∧ s.IsRoot b ∧ a.taskPlan.Precedes b.taskPlan

/-- 根 `a` が、根 `b` より先に来る。根どうしの順番をたどれる。 -/
def Repository.RootOrdered (s : Repository) (a b : Issue) : Prop :=
  Relation.TransGen s.RootPrecedes a b

/-- 外部待ちを加えても同じ仕事を指せるよう、子孫も含め外部待ちを除いた計画で順番をたどる。 -/
def Task.Plan.waitKey (p : Task.Plan) : Task.Plan :=
  { p with children := p.children.map Task.Plan.waitKey, externalRoots := [] }
decreasing_by
  rename_i c hc
  have h := List.sizeOf_lt_of_mem hc
  cases p; simp at h ⊢; omega

/-- 途中の親が未登録でも、子孫の完了から祖先の完了へ、兄弟・根の前提からその後続へ、外部の根から待つ本人へ向かう順番。 -/
def Repository.WaitStep (s : Repository) (x y : Task.Plan) : Prop :=
  (∃ p ∈ s.issues, ∃ c : Issue, c.Descends p ∧ x = c.taskPlan.waitKey ∧ y = p.taskPlan.waitKey) ∨
  (∃ p ∈ s.issues, ∃ a ∈ p.children, ∃ b ∈ p.children, a.taskPlan.Precedes b.taskPlan ∧
    x = a.taskPlan.waitKey ∧ y = b.taskPlan.waitKey) ∨
  (∃ a b, s.RootPrecedes a b ∧ x = a.taskPlan.waitKey ∧ y = b.taskPlan.waitKey) ∨
  (∃ b ∈ s.issues, ∃ a ∈ b.taskPlan.externalRoots, x = a.waitKey ∧ y = b.taskPlan.waitKey)

/-- 木をまたぐ待ちを含む順番に循環がない。 -/
def Repository.WaitsAcyclic (s : Repository) : Prop := WellFounded s.WaitStep

/-- 待ちの循環は Issue の構造の破れなので、Requestor が受け持つ。 -/
def ProjectManager.Norm.waitsAcyclic : ProjectManager.Norm :=
  ⟨Repository.WaitsAcyclic, .requestor⟩

/-- 根の子孫に外部待ちが増えても、同じ根を待ち続ける。リファクタリングはマージ記録を引くので計画そのものを照合する。 -/
def Issue.WaitsForRoot (i R : Issue) : Prop :=
  ∃ w ∈ i.taskPlan.externalRoots, w.waitKey = R.taskPlan.waitKey ∧ (R.Refactoring → w = R.taskPlan)

/-- 待っている根が済まないうちは leaf に着手できない。 -/
theorem Issue.WaitsForRoot.not_startable {i R : Issue} {a : Artifact} {m : Issue → Prop}
    {recorded : Task → Artifact → Prop} (h : i.WaitsForRoot R) (hn : ¬R.DoneAt a m recorded) : ¬i.StartableAt a m recorded := by
  obtain ⟨w, hw, he, hr⟩ := h
  intro hs
  apply hs.2.2.2
  apply Task.Plan.blockedAt_of_external hw
  intro hd
  apply hn
  by_cases hf : R.Refactoring
  · rw [hr hf] at hd
    exact hd
  · have ht := congrArg Task.Plan.task he
    rw [Task.Plan.waitKey, Task.Plan.waitKey] at ht
    change w.task = R.taskPlan.task at ht
    exact ⟨by rw [← ht]; exact hd.1, fun h => absurd h hf, by rw [← ht]; exact hd.2.2⟩

/-- 同じ木では共通の親の中で順番をたどる。別の木では leaf 自身が相手の根の完了を待つ。 -/
def Repository.WaitsFor (s : Repository) (i j : Issue) : Prop :=
  (∃ P ∈ s.issues, ∃ u ∈ P.children, ∃ v ∈ P.children, (i = u ∨ i.Descends u) ∧ (j = v ∨ j.Descends v) ∧
      P.taskPlan.Ordered v.taskPlan u.taskPlan) ∨
    ∃ u v, s.Root i u ∧ s.Root j v ∧ u ≠ v ∧ i.WaitsForRoot v

/-- 作業領域が重なる開いた Issue は、どちらかがもう一方を待つ。開いている leaf の Issue の組で、作業領域が重なり（`Map.Zone.Overlaps`）、
どちらももう一方を待たない（`Repository.WaitsFor`）ものがない。並行して進めると、同じファイルを書き換えて衝突しうるため。
一つの親の中での費用の裏づけは、割り方の費用にある。衝突していた子の組を順番に並べると、割り方の費用が真に下がる
（`Task.Plan.splitCost_replace_after_lt`・`Task.Plan.splitCost_replace_waitOn_lt`）。
作業領域の外に触れて起きる衝突（`PullRequest.OutOfWorkArea`）は問わない。それは承認者が見る。 -/
def Repository.OverlapOrdered (s : Repository) : Prop :=
  ∀ i j, s.OpenIssue i → s.OpenIssue j → i.Leaf → j.Leaf → i ≠ j → i.workArea.Overlaps j.workArea →
    s.WaitsFor i j ∨ s.WaitsFor j i

/-- 作業領域が重なる開いた Issue は、どちらかがもう一方を待つ（Requestor が受け持つ。順番は Issue の構造で、待たせるのは Requestor の手当て）。 -/
def ProjectManager.Norm.overlapOrdered : ProjectManager.Norm :=
  ⟨Repository.OverlapOrdered, .requestor⟩

/-- 承認されたいつもの PR の文書の内容は、どれもその PR を表す（承認者が受け持つ）。見積もりなど、承認者が読む部分を述べずに
取り込まれないようにする。CI が通っていたと同じく、取り込みを事前に止めるのは承認者の仕事なので、承認者が受け持つ。
親の PR・破棄の PR の文書は問わない。 -/
def ProjectManager.Norm.pullRequestDescribes (c : Developer) : ProjectManager.Norm :=
  ⟨fun s => ∀ p, s.Approved (.leaf p) → p.Describes c (s.pullRequestContent (.leaf p)), .approver⟩

/-- 見込みが外れたあと、割り方を見直した。子を持ち済んでいない親 Issue に、見込みを外れた（`PullRequest.Unforeseen`）
マージされた子の PR があれば、今の断面で、その親の割り方は、どの割り直し（`Task.Plan.Resplit`）よりも辞書式に悪くない
（`Task.Plan.SplitNoWorse`）。割り直しはもともと辞書式に悪くならないので、外の巻き込み、中の巻き込み、人が払う費用の
どの段でも真に下げる割り直しが残っていないことになる。取り返しのつかなさを人が払う費用より先に比べるので、
後の段が上がっても、前の段を真に下げる割り直しが残っていれば、破れている。
割り方は割る時点の見込みなので、子の PR で分かったことを、まだ開いている兄弟の割り方に返すため。
比べる相手を、済んだ子を残す割り直しに限るのは、済んだ子は取り消せず、それを捨てる割り方には届かないことがあるため。
辞書式に最小の割り直しを当てれば、いつも満たせる（`Task.Plan.exists_resplit_best`）。 -/
def Repository.Reconsidered (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (s : Repository) : Prop :=
  ∀ P ∈ s.issues, P.children ≠ [] → ¬P.DoneAt s.artifact s.RefactoringMerged →
    (∃ p, s.Merged p ∧ p.issue ∈ P.children ∧ p.Unforeseen c) →
    ∀ j, P.taskPlan.Resplit c automated upper s.artifact (fun q => s.RefactoringMerged ⟨q⟩) j →
      P.taskPlan.SplitNoWorse c automated upper s.artifact j

/-- 見込みが外れたら、割り方を見直している（Requestor が受け持つ。割り直しは、Requestor が Issue を直す手当て）。 -/
def ProjectManager.Norm.reconsidered (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) :
    ProjectManager.Norm :=
  ⟨Repository.Reconsidered c automated upper, .requestor⟩

/-- 先にリファクタリングを置いている。開いている leaf の変更の Issue の作業領域に、断面 `a` でエントロピーがあれば、
先にリファクタリングを待つ（`Issue.waitsFor`）か、置かない理由を持つ（逸脱の段）。乱れた作業領域に変更を重ねると、
エントロピーが積み上がり、読む費用が増え続けるため。 -/
def Issue.RefactoringFirst (c : Developer) (a : Artifact) (i : Issue) : Prop :=
  Admits (i.Leaf → ¬i.Refactoring → 0 < a.entropy c i.workArea → ∃ w ∈ i.waitsFor, w.Refactoring)
    (i.task.refactoringReason = some ·)

/-- 開いている Issue は、どれも先にリファクタリングを置いている（Requestor が受け持つ）。 -/
def ProjectManager.Norm.refactoringFirst (c : Developer) : ProjectManager.Norm :=
  ⟨fun s => ∀ i, s.OpenIssue i → Issue.RefactoringFirst c s.artifact i, .requestor⟩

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

/-- 範囲を変えてマージされた PR の、引き受けなかった要件に行き先がある（Requestor が受け持つ）。 -/
def ProjectManager.Norm.rehomed : ProjectManager.Norm :=
  ⟨fun s => ∀ p, s.Merged p → p.Rescoped → s.Rehomed p, .requestor⟩

/-- 振り返った。上へ取り込まれた短命の統合ブランチは、どれも親のブランチで、それに対応する親 Issue に応える親の PR で
上へ入った。親の PR は、子と承認された PR の表と、取りこぼしの行き先を持つので、子の PR を集めたブランチは、振り返りなしには上へ入らない。 -/
def Repository.Retrospected (s : Repository) : Prop :=
  ∀ b ∈ s.branches, b.role = .shortIntegration → .integrate ∈ b.history →
    ∃ pp : ParentPullRequest, s.Integrated (.parent pp) ∧ pp.source = b.name ∧ s.ParentBranch pp.issue b.name

/-- 上へ取り込まれた親のブランチは、振り返っている（Requestor が受け持つ。親の PR を出すのは Requestor）。 -/
def ProjectManager.Norm.retrospected : ProjectManager.Norm :=
  ⟨Repository.Retrospected, .requestor⟩

/-- 承認された PR が持つ逸脱の理由。いつもの PR は PR の逸脱（`PullRequest.deviations`）、親の PR はブランチの逸脱の理由、
破棄の PR は破棄の理由とブランチの逸脱の理由。見積もりを超えたかは開発者で決まるので、開発者 `c` を取る。 -/
noncomputable def AnyPullRequest.reasons (c : Developer) : AnyPullRequest → List Justification
  | .leaf p => p.deviations c
  | .parent p => p.branchDeviations.map (·.2)
  | .discard p => p.reason :: p.branchDeviations.map (·.2)

/-- 承認された PR の逸脱の理由は、どれも妥当である（承認者が受け持つ）。理由を持つこと（`Admits`）は承認の前に問うが、
妥当か（`Justification.Sound`）は承認者がその場で判定するだけなので、取り込まれたあとにも問う。 -/
def ProjectManager.Norm.soundReasons (c : Developer) : ProjectManager.Norm :=
  ⟨fun s => ∀ p, s.Approved p → ∀ j ∈ p.reasons c, j.Sound, .approver⟩

/-- 範囲を絞って出している（開発者が受け持つ）。外から見える振る舞いの変更は、狭い輪で出してから広げる。
デプロイする役割はモデルになく、変更を絞れる形で作り出し、外に出すのは開発者と読む。デプロイは戻せないので、
破れたと事後に見つけて手当てを求めても、広い輪に出たものは戻らない。それでも、次に広げるデプロイを正すために見張る。
出す前に止めるのは、デプロイの承認者（`Repository.Deployment.approver`）で、承認者は、決まりが問う振る舞いをどれも読む
（`Repository.Deployment.mem_added_or_removed`）。 -/
def ProjectManager.Norm.staged : ProjectManager.Norm :=
  ⟨Repository.Staged, .developer⟩

/-- 少なくとも見張る決まり。PR の文書が PR を表すかと、逸脱の理由が妥当かと、エントロピーは、開発者たち `c` の物差しで問う。
割り方の費用は、それに加えて、自動の証拠 `automated` と使う人から見た言葉 `upper` で測る。 -/
def ProjectManager.Norm.base (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) :
    List ProjectManager.Norm :=
  [
    .ciPassed,
    .conforms,
    .healthy,
    .issueDescribes,
    .overlapOrdered,
    .waitsAcyclic,
    .pullRequestDescribes c,
    .reconsidered c automated upper,
    .refactoringFirst c,
    .rehomed,
    .retrospected,
    .soundReasons c,
    .staged,
  ]

/-! ## リポジトリへの操作

プロジェクトマネージャーがリポジトリに対して行う操作は、Issue を立てて本文を添えることだけに限る。
品質保証の実施（`Repository.record`）も PR のマージ（`Repository.execute`）もデプロイ（`Repository.deploy`）も、
操作の型に置かないことで、そもそも行えないようにする（型の段）。 -/

/-- プロジェクトマネージャーがリポジトリに対して行う操作（型の段）。
設計ルールの導入と、リリースの前の品質保証のために、Issue を立てて本文を添えることだけができる。 -/
inductive ProjectManager.Action where
  | openRuleIssue (i : Issue) (c : Content)                                      -- 設計ルールを導入する Issue を立てる
  | openQualityAssurance (i : Issue) (qa : i.task.QualityAssurance) (c : Content)  -- 品質保証の Issue を立てる

/-- プロジェクトマネージャーの操作を当てたリポジトリ。Issue を足し、その本文を添えるだけで、
幹・ブランチ・PR・承認・デプロイ・品質保証の実施の記録は変えない。 -/
noncomputable def Repository.perform (s : Repository) : ProjectManager.Action → Repository
  | .openRuleIssue i c => (s.addIssue i).describe i c
  | .openQualityAssurance i _ c => (s.addIssue i).describe i c

/-- プロジェクトマネージャーの操作は、幹・ブランチ・PR・承認・親のブランチの対応・デプロイ・品質保証の実施の記録を変えない。 -/
theorem Repository.perform_preserves (s : Repository) (act : ProjectManager.Action) :
    (s.perform act).main = s.main ∧ (s.perform act).branches = s.branches ∧
    (s.perform act).pullRequests = s.pullRequests ∧ (s.perform act).approvals = s.approvals ∧
    (s.perform act).parentBranches = s.parentBranches ∧ (s.perform act).deployments = s.deployments ∧
    (s.perform act).runs = s.runs := by
  cases act <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- プロジェクトマネージャーは、品質保証を実施しない。どの操作を行っても、実施の記録は変わらない。 -/
theorem Repository.recorded_perform_iff (s : Repository) (act : ProjectManager.Action) (i : Issue) (a : Artifact) :
    (s.perform act).Recorded i a ↔ s.Recorded i a := by
  obtain ⟨hm, _, _, _, _, _, hr⟩ := s.perform_preserves act
  simp [Repository.Recorded, hm, hr]

/-- プロジェクトマネージャーは、PR をマージしない。どの操作を行っても、マージされた PR は変わらない。 -/
theorem Repository.merged_perform_iff (s : Repository) (act : ProjectManager.Action) (p : PullRequest) :
    (s.perform act).Merged p ↔ s.Merged p := by
  obtain ⟨_, _, _, ha, _, _, _⟩ := s.perform_preserves act
  simp [Repository.Merged, Repository.Integrated, Repository.Approved, ha]

/-- プロジェクトマネージャーは、PR を取り込まない。どの操作を行っても、取り込まれた PR は変わらない。 -/
theorem Repository.integrated_perform_iff (s : Repository) (act : ProjectManager.Action) (p : AnyPullRequest) :
    (s.perform act).Integrated p ↔ s.Integrated p := by
  obtain ⟨_, _, _, ha, _, _, _⟩ := s.perform_preserves act
  simp [Repository.Integrated, Repository.Approved, ha]

/-- プロジェクトマネージャーの操作は、どの Issue も解決しない。解決は幹・ブランチ・親のブランチの対応・実施の記録から決まるため。 -/
theorem Repository.resolved_perform_iff (s : Repository) (act : ProjectManager.Action) (i : Issue) :
    (s.perform act).Resolved i ↔ s.Resolved i := by
  obtain ⟨hm, hb, _, _, hp, _, hr⟩ := s.perform_preserves act
  exact Repository.resolved_congr hm hb hp i hr

/-- プロジェクトマネージャーの操作は、デプロイも行わない。 -/
theorem Repository.deployed_perform (s : Repository) (act : ProjectManager.Action) :
    (s.perform act).deployed = s.deployed := by
  obtain ⟨_, _, _, _, _, hd, _⟩ := s.perform_preserves act
  simp [Repository.deployed, hd]

/-! ## プロジェクトマネージャー -/

/-- プロジェクトマネージャー。見張る決まりの集まりを持ち、破れた決まりの受け持ちに手当てを求め、
デプロイの求めに対して品質保証を始めるきっかけを作る。 -/
structure ProjectManager where
  developer : Developer                                         -- 費用・逸脱・エントロピーを測る、開発者たちの物差し
  automated : List Evidence                                     -- 割り方の費用で、人が確かめなくてよい自動の証拠
  upper : DomainModeling.Context                                -- 割り方の費用で、既定の形を測る、使う人から見た言葉
  norms : List ProjectManager.Norm                              -- 見張る決まり
  base : ∀ n ∈ ProjectManager.Norm.base developer automated upper, n ∈ norms  -- 少なくとも見張る決まりを、すべて含む
  asked : Repository → ProjectManager.Owner → Prop              -- その状態で、その役割に手当てを求めている
  triggered : Repository → Repository.Deployment → ProjectManager.Action → Prop  -- その状態でそのデプロイの求めに対し、行っている操作

/-- 見張っている。その状態で破れている決まりがあれば、その受け持ちに手当てを求めている。 -/
def ProjectManager.Watches (pm : ProjectManager) (s : Repository) : Prop :=
  ∀ n ∈ pm.norms, ¬n.Holds s → pm.asked s n.owner

/-- 一歩ごとに見張る。リポジトリが一歩変わるたびに、変わったあとの状態を見張っている。 -/
def ProjectManager.Responds (pm : ProjectManager) : Prop :=
  ∀ s t, Repository.Step s t → pm.Watches t

/-- 見張っていれば、CI が通っていない PR が取り込まれたとき、承認者に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_approver_of_ci_not_passed {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {p : AnyPullRequest} (hi : s.Integrated p) {ci : PullRequest.CI} (hc : p.ci? = some ci)
    (hn : ¬ci.Passed) : pm.asked s .approver :=
  h ProjectManager.Norm.ciPassed (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall p hi ci hc)

/-- 見張っていれば、断面が設計ルールに適合しなくなったとき、開発者に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_developer_of_not_conforms {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) (hn : ¬s.artifact.Conforms) : pm.asked s .developer :=
  h ProjectManager.Norm.conforms (pm.base _ (by simp [ProjectManager.Norm.base])) hn

/-- 見張っていれば、Issue の構造が崩れたとき、Requestor に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_unhealthy {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) (hn : ¬s.Healthy) : pm.asked s .requestor :=
  h ProjectManager.Norm.healthy (pm.base _ (by simp [ProjectManager.Norm.base])) hn

/-- 見張っていれば、開いている leaf の Issue の本文が作業領域を述べないとき、Requestor に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_no_zone {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {i : Issue} (ho : s.OpenIssue i) (hl : i.Leaf)
    (hn : ¬∃ q ∈ (s.issueContent i).points, i.States (.workArea i.workArea) q ∧ q.topic = Issue.Leaf.Reader.Question.workArea) :
    pm.asked s .requestor :=
  h ProjectManager.Norm.issueDescribes (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall i ho hl).zone_mem

/-- 見張っていれば、作業領域が重なり、どちらももう一方を待たない開いた leaf の Issue の組があるとき、Requestor に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_overlap {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {i j : Issue} (hi : s.OpenIssue i) (hj : s.OpenIssue j) (hli : i.Leaf) (hlj : j.Leaf)
    (hne : i ≠ j) (ho : i.workArea.Overlaps j.workArea) (hn : ¬s.WaitsFor i j) (hn' : ¬s.WaitsFor j i) :
    pm.asked s .requestor :=
  h ProjectManager.Norm.overlapOrdered (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => (hall i j hi hj hli hlj hne ho).elim hn hn'

/-- 木をまたぐ待ちを含め、順番が自分に戻れば Requestor に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_wait_cycle {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {x : Task.Plan} (hc : Relation.TransGen s.WaitStep x x) :
    pm.asked s .requestor := by
  refine h ProjectManager.Norm.waitsAcyclic (pm.base _ (by simp [ProjectManager.Norm.base])) ?_
  intro hw
  induction x using (WellFounded.transGen hw).induction with
  | _ x ih => exact ih x hc hc

/-- 二つの根の子孫が互いに相手の根を待てば、子孫から根へ戻る辺を含む循環になる。 -/
theorem ProjectManager.Watches.asks_requestor_of_mutual_wait {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {P Q i j : Issue} (hp : P ∈ s.issues) (hq : Q ∈ s.issues)
    (hi : i ∈ s.issues) (hj : j ∈ s.issues) (hip : i.Descends P) (hjq : j.Descends Q)
    (hiQ : Q.taskPlan ∈ i.taskPlan.externalRoots) (hjP : P.taskPlan ∈ j.taskPlan.externalRoots) :
    pm.asked s .requestor := by
  have pi : s.WaitStep i.taskPlan.waitKey P.taskPlan.waitKey := .inl ⟨P, hp, i, hip, rfl, rfl⟩
  have jp : s.WaitStep P.taskPlan.waitKey j.taskPlan.waitKey :=
    .inr (.inr (.inr ⟨j, hj, _, hjP, rfl, rfl⟩))
  have qj : s.WaitStep j.taskPlan.waitKey Q.taskPlan.waitKey := .inl ⟨Q, hq, j, hjq, rfl, rfl⟩
  have iq : s.WaitStep Q.taskPlan.waitKey i.taskPlan.waitKey :=
    .inr (.inr (.inr ⟨i, hi, _, hiQ, rfl, rfl⟩))
  exact h.asks_requestor_of_wait_cycle (.tail (.tail (.tail (.single pi) jp) qj) iq)

-- 孫どうしの相互待ち。登録されているのが根と孫だけでも、中間の親を飛び越えて循環を検出する。
example {pm : ProjectManager} {s : Repository} (h : pm.Watches s)
    {P Q A B i j : Issue} (hs : s.issues = [P, Q, i, j])
    (hi : i ∈ A.children) (ha : A ∈ P.children) (hj : j ∈ B.children) (hb : B ∈ Q.children)
    (hiQ : Q.taskPlan ∈ i.taskPlan.externalRoots) (hjP : P.taskPlan ∈ j.taskPlan.externalRoots) :
    pm.asked s .requestor := by
  exact h.asks_requestor_of_mutual_wait (P := P) (Q := Q) (i := i) (j := j)
    (by simp [hs]) (by simp [hs]) (by simp [hs]) (by simp [hs])
    (.trans hi (.child ha)) (.trans hj (.child hb)) hiQ hjP

/-- 見張っていれば、承認されたいつもの PR の文書が見積もりを述べないとき、承認者に手当てを求めている。
見積もりは、承認者が読む部分（`PullRequest.Approver.parts`）にいつもあるため。 -/
theorem ProjectManager.Watches.asks_approver_of_no_estimate {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {p : PullRequest} (ha : s.Approved (.leaf p))
    (hn : ¬∃ q ∈ (s.pullRequestContent (.leaf p)).points, p.States .estimate q) : pm.asked s .approver :=
  h (ProjectManager.Norm.pullRequestDescribes pm.developer) (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn <| by
      obtain ⟨q, hq, hs, _⟩ := (hall p ha).complete .estimate (by simp [PullRequest.Approver.parts])
      exact ⟨q, hq, hs⟩

/-- 見張っていれば、見込みを外れた子の PR を持つ、子を持ち済んでいない親 Issue に、辞書式に真に良い割り直しがあるとき
（今の割り方が、その割り直しより悪くないとは言えないとき）、Requestor に割り直しを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_better_resplit {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {P : Issue} (hP : P ∈ s.issues) (hc : P.children ≠ [])
    (hd : ¬P.DoneAt s.artifact s.RefactoringMerged) {p : PullRequest} (hm : s.Merged p) (hp : p.issue ∈ P.children)
    (hu : p.Unforeseen pm.developer) {j : Task.Plan}
    (hj : P.taskPlan.Resplit pm.developer pm.automated pm.upper s.artifact (fun q => s.RefactoringMerged ⟨q⟩) j)
    (hn : ¬P.taskPlan.SplitNoWorse pm.developer pm.automated pm.upper s.artifact j) :
    pm.asked s .requestor :=
  h (ProjectManager.Norm.reconsidered pm.developer pm.automated pm.upper)
    (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall P hP hc hd ⟨p, hm, hp, hu⟩ j hj)

/-- 見張っていれば、エントロピーがある作業領域の変更の Issue が、リファクタリングも置かない理由も持たないとき、
Requestor に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_requestor_of_no_refactoring {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {i : Issue} (ho : s.OpenIssue i) (hn : ¬Issue.RefactoringFirst pm.developer s.artifact i) :
    pm.asked s .requestor :=
  h (ProjectManager.Norm.refactoringFirst pm.developer) (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall i ho)

/-- 見張っていれば、承認された PR の逸脱の理由に妥当でないものがあるとき、承認者に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_approver_of_unsound {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {p : AnyPullRequest} (ha : s.Approved p) {j : Justification} (hj : j ∈ p.reasons pm.developer)
    (hn : ¬j.Sound) : pm.asked s .approver :=
  h (ProjectManager.Norm.soundReasons pm.developer) (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall p ha j hj)

/-- 見張っていれば、外から見える振る舞いの有無を、狭い輪で出さずに広い輪で変えたデプロイがあるとき、開発者に手当てを求めている。 -/
theorem ProjectManager.Watches.asks_developer_of_unstaged {pm : ProjectManager} {s : Repository}
    (h : pm.Watches s) {pre post : List Repository.Deployment} {d : Repository.Deployment}
    (heq : s.deployed = pre ++ d :: post) (hk : 0 < d.scope) {b : Behavior} (hb : b.Exposed)
    (hc : Repository.Deployment.LiveAt pre d.scope b ↔ b ∉ d.artifact.spec.behaviors)
    (hn : ¬Repository.Deployment.TriedNarrower pre d b) : pm.asked s .developer :=
  h ProjectManager.Norm.staged (pm.base _ (by simp [ProjectManager.Norm.base]))
    fun hall => hn (hall pre d post heq hk b hb hc)

/-! ## リリースの前の品質保証

リリースの前の品質保証が、誰かが思い出したときだけ起きるのを避ける。
デプロイを求める幹の断面について、品質保証の Issue が解決されておらず開いてもいないとき、
プロジェクトマネージャーが品質保証の Issue を立ててきっかけを作る。
プロジェクトマネージャーは品質保証の実施もマージもせず、担い手の役割の定義はここには置かない。 -/

/-- 本文の内容が、断面 `a` を品質保証の対象として示している。
`Issue` 自体は対象の断面を持たないため、開いている品質保証の Issue がどの断面を対象としているかは、
本文の内容（`Repository.issueContent`）から読み取る。 -/
opaque ProjectManager.TargetsArtifact : Content → Artifact → Prop

/-- 断面 `a` について、品質保証の Issue が解決されている。
その断面に対する品質保証の実施が記録された Issue がある。`Repository.Recorded` から、
その Issue が品質保証であり解決されていることも従う。 -/
def Repository.QualityAssuranceResolved (s : Repository) (a : Artifact) : Prop :=
  ∃ i, i.task.QualityAssurance ∧ s.Recorded i a

/-- 断面 `a` について品質保証が解決されていれば、その断面で実施が記録され解決された品質保証の Issue がある。 -/
theorem Repository.QualityAssuranceResolved.exists_resolved {s : Repository} {a : Artifact}
    (h : s.QualityAssuranceResolved a) : ∃ i, i.task.QualityAssurance ∧ s.Resolved i ∧ s.Recorded i a := by
  obtain ⟨i, hq, hr⟩ := h
  exact ⟨i, hq, .qa hq hr, hr⟩

/-- 品質保証の実施を記録すれば、その断面について品質保証の Issue が解決される。 -/
theorem Repository.qualityAssuranceResolved_record (s : Repository) (r : Repository.Run) (h : s.Recordable r) :
    (s.record r h).QualityAssuranceResolved r.artifact :=
  ⟨r.issue, r.qa, s.runs, r, [], rfl, h.2.2, rfl, rfl, h.1, h.2.1⟩

/-- プロジェクトマネージャーの操作は、品質保証の解決状態を変えない。 -/
theorem Repository.qualityAssuranceResolved_perform_iff (s : Repository) (act : ProjectManager.Action) (a : Artifact) :
    (s.perform act).QualityAssuranceResolved a ↔ s.QualityAssuranceResolved a := by
  simp [Repository.QualityAssuranceResolved, Repository.recorded_perform_iff]

/-- デプロイしても、品質保証の解決状態は変わらない。狭い輪に出したあと、同じ断面を広い輪へ広げるときも引き継がれる。 -/
theorem Repository.qualityAssuranceResolved_deploy_iff (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (art : Artifact) :
    (s.deploy n k a).QualityAssuranceResolved art ↔ s.QualityAssuranceResolved art := by
  simp [Repository.QualityAssuranceResolved, Repository.Recorded, Repository.deploy]

/-- 断面 `a` について、品質保証の Issue が開いている。
リポジトリにありまだ解決されていない品質保証の Issue で、本文が断面 `a` を対象として示しているものがある。 -/
def Repository.QualityAssuranceOpen (s : Repository) (a : Artifact) : Prop :=
  ∃ i, s.OpenIssue i ∧ i.task.QualityAssurance ∧ ProjectManager.TargetsArtifact (s.issueContent i) a

/-- 断面 `a` について、品質保証の Issue を立てる必要がある。
品質保証の Issue が解決されておらず、開いてもいない。 -/
def Repository.NeedsQualityAssurance (s : Repository) (a : Artifact) : Prop :=
  ¬s.QualityAssuranceResolved a ∧ ¬s.QualityAssuranceOpen a

/-- 操作 `act` は、状態 `s` で断面 `a` についての品質保証の Issue を新しく立てる操作である。
まだリポジトリになく解決もされていない品質保証の Issue を足し、本文で断面 `a` を対象として示す。 -/
def ProjectManager.Action.OpensQualityAssurance (act : ProjectManager.Action) (s : Repository) (a : Artifact) : Prop :=
  ∃ i hq c, act = .openQualityAssurance i hq c ∧ i ∉ s.issues ∧ ¬s.Resolved i ∧
    ProjectManager.TargetsArtifact c a

/-- 断面 `a` についての品質保証の Issue を立てる操作を行うと、その断面について品質保証の Issue が開いた状態になる。 -/
theorem ProjectManager.Action.OpensQualityAssurance.opens {act : ProjectManager.Action} {s : Repository}
    {a : Artifact} (h : act.OpensQualityAssurance s a) :
    (s.perform act).QualityAssuranceOpen a := by
  obtain ⟨i, hq, c, rfl, _, hnr, hc⟩ := h
  refine ⟨i, ⟨?_, ?_⟩, hq, ?_⟩
  · simp [Repository.perform, Repository.describe, Repository.addIssue]
  · exact mt (Repository.resolved_perform_iff s (.openQualityAssurance i hq c) i).mp hnr
  · simpa [Repository.perform, Repository.describe] using hc

/-- 品質保証の Issue を新しく立てても、すでに開いている他の断面の品質保証の Issue は開いたまま残る。 -/
theorem ProjectManager.Action.OpensQualityAssurance.preserves_open {act : ProjectManager.Action} {s : Repository}
    {a a' : Artifact} (h : act.OpensQualityAssurance s a)
    (ho : s.QualityAssuranceOpen a') : (s.perform act).QualityAssuranceOpen a' := by
  obtain ⟨i, hq, c, rfl, hni, _, _⟩ := h
  obtain ⟨j, ⟨hjm, hnr⟩, hjq, hjc⟩ := ho
  have hne : j ≠ i := fun he => hni (he ▸ hjm)
  refine ⟨j, ⟨?_, ?_⟩, hjq, ?_⟩
  · simp [Repository.perform, Repository.describe, Repository.addIssue, hjm]
  · exact mt (Repository.resolved_perform_iff s (.openQualityAssurance i hq c) j).mp hnr
  · simpa [Repository.perform, Repository.describe, Repository.addIssue, hne] using hjc

/-- リリースの前に品質保証の Issue を立てる（条件の段）。
デプロイを求める幹の断面について、品質保証の Issue が解決されておらず開いてもいないとき、
その断面の品質保証の Issue を立てる操作を行う。すでに解決されているか開いている断面については、新たに立てない。 -/
def ProjectManager.TriggersQualityAssurance : ProjectManager → Prop :=
  Accepts fun pm =>
    ∀ s (d : Repository.Deployment),
      d.point ≤ s.main.history.length → d.artifact = s.main.artifactAt d.point →
        (s.NeedsQualityAssurance d.artifact →
          ∃ act, pm.triggered s d act ∧ act.OpensQualityAssurance s d.artifact) ∧
        (¬s.NeedsQualityAssurance d.artifact → ∀ act, ¬pm.triggered s d act)

/-- デプロイを求める幹の断面について、品質保証の Issue が解決されておらず開いてもいないとき、
プロジェクトマネージャーは品質保証の Issue を立てる。その操作のあと品質保証の Issue は開いた状態になり、
品質保証の実施も PR のマージも行われない。 -/
theorem ProjectManager.TriggersQualityAssurance.opens_for_deployRequest {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} {n : Nat} (k : Nat)
    (hn : n ≤ s.main.history.length) (hneed : s.NeedsQualityAssurance (s.main.artifactAt n)) :
    ∃ act, pm.triggered s (s.deployRequest n k) act ∧
      (s.perform act).QualityAssuranceOpen (s.main.artifactAt n) ∧
      ¬(s.perform act).QualityAssuranceResolved (s.main.artifactAt n) ∧
      (∀ i a, (s.perform act).Recorded i a ↔ s.Recorded i a) ∧
      (∀ p, (s.perform act).Merged p ↔ s.Merged p) := by
  obtain ⟨act, htr, hop⟩ := (h s (s.deployRequest n k) hn rfl).1 hneed
  refine ⟨act, htr, hop.opens, ?_, s.recorded_perform_iff act, s.merged_perform_iff act⟩
  exact mt (s.qualityAssuranceResolved_perform_iff act _).mp hneed.1

/-- 求める断面について品質保証の Issue がすでに解決されていれば、新たに立てない。 -/
theorem ProjectManager.TriggersQualityAssurance.not_triggered_of_resolved {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} {d : Repository.Deployment}
    (hp : d.point ≤ s.main.history.length) (ha : d.artifact = s.main.artifactAt d.point)
    (hr : s.QualityAssuranceResolved d.artifact) : ∀ act, ¬pm.triggered s d act :=
  (h s d hp ha).2 fun hneed => hneed.1 hr

/-- 求める断面について品質保証の Issue がすでに開いていれば、重複して立てない。 -/
theorem ProjectManager.TriggersQualityAssurance.not_triggered_of_open {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} {d : Repository.Deployment}
    (hp : d.point ≤ s.main.history.length) (ha : d.artifact = s.main.artifactAt d.point)
    (ho : s.QualityAssuranceOpen d.artifact) : ∀ act, ¬pm.triggered s d act :=
  (h s d hp ha).2 fun hneed => hneed.2 ho

/-- 品質保証の Issue を一度立てたあとは、同じ断面のデプロイを求めても重複して立てない。 -/
theorem ProjectManager.TriggersQualityAssurance.not_triggered_after_open {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} {n : Nat} (k : Nat)
    (hn : n ≤ s.main.history.length) {act : ProjectManager.Action}
    (hop : act.OpensQualityAssurance s (s.main.artifactAt n)) :
    ∀ act', ¬pm.triggered (s.perform act) ((s.perform act).deployRequest n k) act' := by
  obtain ⟨hm, _, _, _, _, _, _⟩ := s.perform_preserves act
  refine h.not_triggered_of_open (by simpa [Repository.deployRequest, hm] using hn) rfl ?_
  simpa [Repository.deployRequest, hm] using hop.opens

/-- 実施を記録して品質保証の Issue が解決されたあとは、その断面のデプロイを求めても新たに立てない。 -/
theorem ProjectManager.TriggersQualityAssurance.not_triggered_after_record {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} (r : Repository.Run) (hr : s.Recordable r) (k : Nat) :
    ∀ act, ¬pm.triggered (s.record r hr) ((s.record r hr).deployRequest r.point k) act := by
  refine h.not_triggered_of_resolved (by simpa [Repository.deployRequest, Repository.record] using hr.1) rfl ?_
  simpa [Repository.deployRequest, Repository.record, ← hr.2.1] using s.qualityAssuranceResolved_record r hr

/-- 品質保証が解決された断面を狭い輪に出したあと、同じ断面を広い輪へ広げるときも新たに立てない。 -/
theorem ProjectManager.TriggersQualityAssurance.not_triggered_on_widen {pm : ProjectManager}
    (h : pm.TriggersQualityAssurance) {s : Repository} {n k : Nat} (k' : Nat)
    (hn : n ≤ s.main.history.length) (hr : s.QualityAssuranceResolved (s.main.artifactAt n))
    (a : Repository.Deployment.Approval (s.deployRequest n k)) :
    ∀ act, ¬pm.triggered (s.deploy n k a) ((s.deploy n k a).deployRequest n k') act := by
  refine h.not_triggered_of_resolved (by simpa [Repository.deployRequest] using hn) rfl ?_
  simpa [Repository.deployRequest, Repository.qualityAssuranceResolved_deploy_iff] using hr

/-- 検算。別の断面に対する品質保証の Issue が解決されていても、求める新しい断面について開いていなければ、
プロジェクトマネージャーはその新しい断面について品質保証の Issue を立てる。 -/
example {pm : ProjectManager} (h : pm.TriggersQualityAssurance) {s : Repository} (hempty : s.runs = [])
    (r : Repository.Run) (hr : s.Recordable r) {n : Nat} (k : Nat)
    (hn : n ≤ s.main.history.length) (hne : s.main.artifactAt n ≠ r.artifact)
    (hno : ¬(s.record r hr).QualityAssuranceOpen (s.main.artifactAt n)) :
    (s.record r hr).Resolved r.issue ∧
      ∃ act, pm.triggered (s.record r hr) ((s.record r hr).deployRequest n k) act ∧
        act.OpensQualityAssurance (s.record r hr) (s.main.artifactAt n) := by
  refine ⟨s.resolved_record r hr, ?_⟩
  have hnres : ¬(s.record r hr).QualityAssuranceResolved (s.main.artifactAt n) := by
    rintro ⟨i, _, past, p, rest, hruns, _, _, hp, _, _⟩
    simp only [Repository.record, hempty, List.nil_append] at hruns
    cases past with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hruns
      exact hne (hp ▸ congrArg Repository.Run.artifact hruns.1.symm)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at hruns
      cases xs <;> simp at hruns
  exact (h (s.record r hr) ((s.record r hr).deployRequest n k)
    (by simpa [Repository.deployRequest, Repository.record] using hn) rfl).1 ⟨hnres, hno⟩

/-- 検算。別の断面について品質保証の Issue が開いていても、求める断面を指していなければ、
求める断面について品質保証の Issue を立てる。 -/
example {pm : ProjectManager} (h : pm.TriggersQualityAssurance) {s : Repository} (hempty : s.runs = [])
    {i : Issue} (hissues : s.issues = [i]) {n : Nat} (k : Nat) (hn : n ≤ s.main.history.length)
    (hnt : ¬ProjectManager.TargetsArtifact (s.issueContent i) (s.main.artifactAt n)) :
    ∃ act, pm.triggered s (s.deployRequest n k) act ∧
      act.OpensQualityAssurance s (s.main.artifactAt n) := by
  have hnres : ¬s.QualityAssuranceResolved (s.main.artifactAt n) := by
    rintro ⟨_, _, past, p, rest, hruns, _⟩
    rw [hempty] at hruns
    cases past <;> simp at hruns
  have hno : ¬s.QualityAssuranceOpen (s.main.artifactAt n) := by
    rintro ⟨j, ⟨hjm, _⟩, _, hjt⟩
    rw [hissues, List.mem_singleton] at hjm
    exact hnt (hjm ▸ hjt)
  exact (h s (s.deployRequest n k) hn rfl).1 ⟨hnres, hno⟩

/-- 検算。品質保証の Issue を立てる操作を行っても、その Issue は開いたままで解決されず、
品質保証の実施も PR のマージも行われない。 -/
example {s : Repository} {i : Issue} (hq : i.task.QualityAssurance) (c : Content)
    (hnr : ¬s.Resolved i) (p : PullRequest) :
    let act := ProjectManager.Action.openQualityAssurance i hq c
    (s.perform act).OpenIssue i ∧ ¬(s.perform act).Resolved i ∧
      (s.perform act).runs = s.runs ∧ ((s.perform act).Merged p ↔ s.Merged p) := by
  refine ⟨⟨by simp [Repository.perform, Repository.describe, Repository.addIssue], ?_⟩, ?_, rfl,
    s.merged_perform_iff _ p⟩
  · exact mt (s.resolved_perform_iff _ i).mp hnr
  · exact mt (s.resolved_perform_iff _ i).mp hnr

/-! ## ルールの導入

見張る決まりが足りないと分かれば（同じ破れがくり返されるなど）、プロジェクトマネージャーが決まりを足す。
断面に設計ルールが足りないと分かれば、その変更を変更要件として明示的に求める Issue を書く。
設計ルールは、明確な要請があるときだけ変える（`PullRequest.RulesRequested`）ので、導入もその道を通る。 -/

/-- プロセスの決まりを導入する。見張る決まりに `n` を足す。 -/
def ProjectManager.introduce (pm : ProjectManager) (n : ProjectManager.Norm) : ProjectManager where
  developer := pm.developer
  automated := pm.automated
  upper := pm.upper
  norms := pm.norms ++ [n]
  base := fun m hm => List.mem_append_left _ (pm.base m hm)
  asked := pm.asked
  triggered := pm.triggered

/-- 決まりを導入しても、それまでの決まりは見張り続ける。 -/
theorem ProjectManager.introduce_norms (pm : ProjectManager) (n : ProjectManager.Norm) :
    ∀ m ∈ pm.norms, m ∈ (pm.introduce n).norms :=
  fun _ hm => List.mem_append_left _ hm

/-- 決まりを導入しても、リリースの前の品質保証のきっかけを作り続ける。 -/
theorem ProjectManager.introduce_triggersQualityAssurance {pm : ProjectManager} (n : ProjectManager.Norm)
    (h : pm.TriggersQualityAssurance) : (pm.introduce n).TriggersQualityAssurance :=
  h

/-- 設計ルールを導入する Issue。状態 `s` の断面の仕様で、設計ルールの変更を変更要件として明示的に求め、
当てたあとのどのルールも、出どころを指すなら、当てたあとの仕様の要件を指す。 -/
def ProjectManager.RuleIssue (s : Repository) (i : Issue) : Prop :=
  i.changeRequest.ChangesRules s.artifact.spec ∧
    let sp := i.changeRequest.applySpec s.artifact.spec
    ∀ u ∈ sp.rules, ∀ r ∈ u.basis, r ∈ sp.requirements

end Knowledge.Development
