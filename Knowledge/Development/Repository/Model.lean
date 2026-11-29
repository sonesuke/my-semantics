import Knowledge.Development.Artifact.Model
import Knowledge.Development.Issue.Model
import Knowledge.Development.PullRequest.Model

/-! # Repositoryのモデル -/

namespace Knowledge.Development

/-- 親 Issue のブランチ。main から分かれた時点の成果物と、そこに積み重ねた子の PR の履歴を持つ。
大きな親 Issue は自分のブランチを持ち、子の PR をそこに集め、最後に親の PR で main に入れる。
途中の状態を main に入れず、親の PR の承認で必ず振り返るため。 -/
structure Branch where
  issue : Issue                        -- このブランチの親 Issue
  start : Artifact                     -- main から分かれた時点の成果物
  merged : List PullRequest.Approved   -- 子の PR のマージの履歴（古い順）

/-- リポジトリ状態。今の成果物も、IssueとPRの状態も持たず、最初の成果物とマージの履歴から求める。
状態を別に持つと、履歴と食い違い得るため。 -/
structure Repository where
  initial : Artifact                  -- 最初の成果物
  merged : List PullRequest.Approved  -- main のマージの履歴（古い順）
  issues : List Issue                 -- 作られたすべてのIssue
  pullRequests : List PullRequest     -- 作られたすべてのPR
  branches : List Branch              -- 親 Issue のブランチ

/-- 成果物 `a` に、PRを順にマージした後の成果物。 -/
def Artifact.mergeAll (a : Artifact) : List PullRequest.Approved → Artifact
  | [] => a
  | p :: ps => p.1.result.mergeAll ps

/-- 履歴が一貫している。どのPRも、その時点の成果物に適用可能である。
正しさは求めない。逸脱の理由はPRが必ず示し、受け入れるかは承認で判断する。 -/
def Artifact.Mergeable (a : Artifact) : List PullRequest.Approved → Prop
  | [] => True
  | p :: ps => p.1.Applicable a ∧ p.1.result.Mergeable ps

/-- ブランチの今の成果物。分かれた時点の成果物に、子の PR を順にマージしたもの。
子の Issue が済んだか・Blocked かは、この成果物に対して決まる。 -/
def Branch.artifact (b : Branch) : Artifact :=
  b.start.mergeAll b.merged

/-- ブランチの履歴が一貫している。どの子の PR も、その時点のブランチの成果物に適用可能である。 -/
def Branch.Consistent (b : Branch) : Prop :=
  b.start.Mergeable b.merged

/-- 今の成果物（main） -/
def Repository.artifact (s : Repository) : Artifact :=
  s.initial.mergeAll s.merged

/-- 一貫している -/
def Repository.Consistent (s : Repository) : Prop :=
  s.initial.Mergeable s.merged

/-- マージされた。マージの履歴に含まれる。 -/
def Repository.Merged (s : Repository) (p : PullRequest) : Prop :=
  p ∈ s.merged.map (·.1)

/-- 成果物 `a` からPRを順にマージする間に、Issue `i` に応えて範囲を届けたPRがある。 -/
def Artifact.ResolvesAlong (a : Artifact) (i : Issue) : List PullRequest.Approved → Prop
  | [] => False
  | p :: ps => (p.1.issue = i ∧ p.1.Applicable a ∧ p.1.Delivers) ∨ p.1.result.ResolvesAlong i ps

/-- 解決された。マージの履歴の中に、その時点の成果物でIssueに応えて範囲を届けたPRがある。
PRは承認されてマージされ、承認は範囲の変更を認めることでもあるので、範囲を変えていても解決とみなす。 -/
def Repository.Resolved (s : Repository) (i : Issue) : Prop :=
  s.initial.ResolvesAlong i s.merged

/-- 開いているPR -/
def Repository.OpenPullRequest (s : Repository) (p : PullRequest) : Prop :=
  p ∈ s.pullRequests ∧ ¬s.Merged p

/-- 開いているIssue -/
def Repository.OpenIssue (s : Repository) (i : Issue) : Prop :=
  i ∈ s.issues ∧ ¬s.Resolved i

end Knowledge.Development
