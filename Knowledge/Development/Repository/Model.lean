import Knowledge.Development.Artifact.Model
import Knowledge.Development.Issue.Model
import Knowledge.Development.PullRequest.Model

/-! # Repositoryのモデル

リポジトリは、ブランチの集まり。main もブランチの一つ（幹）で、どのブランチも、役割・分かれ元・出来事の履歴を持つ。
ブランチは Issue に依存しない。どの Issue のためのブランチかは、ブランチの側では持たない。 -/

namespace Knowledge.Development

/-! ## マージの積み重ね -/

/-- 成果物 `a` に、PRを順にマージした後の成果物。 -/
def Artifact.mergeAll (a : Artifact) : List PullRequest.Approved → Artifact
  | [] => a
  | p :: ps => p.1.result.mergeAll ps

/-- 履歴が一貫している。どのPRも、その時点の成果物に適用可能である。
正しさは求めない。逸脱の理由はPRが必ず示し、受け入れるかは承認で判断する。 -/
def Artifact.Mergeable (a : Artifact) : List PullRequest.Approved → Prop
  | [] => True
  | p :: ps => p.1.Applicable a ∧ p.1.result.Mergeable ps

/-! ## ブランチ -/

/-- ブランチの役割。途中では変わらない。変えたいときは、ブランチを切り直す。
役割によって、分かれ元を持つか、閉じるかが変わるため、ブランチの一生を通じて一つに決める。 -/
inductive Branch.Role where
  | trunk             -- 幹。main。分かれ元を持たない
  | longIntegration   -- 長命の統合。develop のように、子の PR を受け続け、閉じなくてよい
  | shortIntegration  -- 短命の統合。子の PR を集め、上へ取り込んで閉じる
  | work              -- 作業。実装の変更を積み、PR で上へ取り込んで閉じる
  deriving DecidableEq

/-- 分かれ元。どのブランチの、どの時点（出来事の数）から分かれたか。 -/
structure Branch.Origin where
  branch : String  -- 分かれ元のブランチの名前
  point : Nat      -- 分かれた時点（分かれ元の履歴の、先頭からの出来事の数）

/-- ブランチの出来事。履歴は、これを古い順に並べたもの。 -/
inductive Branch.Event where
  | merge (p : PullRequest.Approved)    -- 子の PR のマージ。成果物は PR の結果になる
  | update (point : Nat) (result : Artifact)  -- アップデート。分かれ元の、その時点までを取り込む（PR なし）。成果物は衝突の解消を含めた結果になる
  | integrate                           -- 上への取り込み。PR で分かれ元へ入れた。このブランチの成果物は変わらない
  | close                               -- 閉じる

/-- ブランチ。役割・分かれ元・出来事の履歴を持つ。今の成果物も、閉じたかどうかも、状態としては持たず、履歴から求める。
状態を別に持つと、履歴と食い違い得るため。Issue には依存しない。ブランチは、Issue のためだけでなく、
develop のように Issue と関係なく生きることもあるため。 -/
structure Branch where
  name : String                   -- 名前
  role : Branch.Role              -- 役割
  origin : Option Branch.Origin   -- 分かれ元（幹だけは持たない）
  start : Artifact                -- 分かれた時点の成果物（幹では、最初の成果物）
  history : List Branch.Event     -- 出来事の履歴（古い順）

/-- 出来事を一つ当てた成果物。 -/
def Branch.Event.apply (a : Artifact) : Branch.Event → Artifact
  | .merge p => p.1.result
  | .update _ r => r
  | .integrate => a
  | .close => a

/-- 成果物 `a` に、出来事を順に当てた成果物。 -/
def Artifact.replay (a : Artifact) : List Branch.Event → Artifact
  | [] => a
  | e :: es => (e.apply a).replay es

/-- 出来事が一貫している。子の PR は、どれもその時点の成果物に適用可能である。 -/
def Artifact.Replayable (a : Artifact) : List Branch.Event → Prop
  | [] => True
  | e :: es => (∀ p, e = .merge p → p.1.Applicable a) ∧ (e.apply a).Replayable es

/-- 子の PR のマージである。 -/
def Branch.Event.IsMerge : Branch.Event → Prop
  | .merge _ => True
  | _ => False

/-- ブランチの今の成果物。分かれた時点の成果物に、出来事を順に当てたもの。
子の Issue が済んだか・Blocked かは、この成果物に対して決まる。 -/
def Branch.artifact (b : Branch) : Artifact :=
  b.start.replay b.history

/-- ある時点（先頭からの出来事の数）の、ブランチの成果物。分かれ元は、この時点の成果物から分かれる。 -/
def Branch.artifactAt (b : Branch) (n : Nat) : Artifact :=
  b.start.replay (b.history.take n)

/-- 子の PR のマージの履歴（古い順）。 -/
def Branch.merged (b : Branch) : List PullRequest.Approved :=
  b.history.filterMap fun
    | .merge p => some p
    | _ => none

/-- 閉じた。履歴に、閉じる出来事がある。 -/
def Branch.Closed (b : Branch) : Prop :=
  .close ∈ b.history

/-- ブランチの履歴が一貫している。どの子の PR も、その時点のブランチの成果物に適用可能である。 -/
def Branch.Consistent (b : Branch) : Prop :=
  b.start.Replayable b.history

/-- 出来事を一つ積んだブランチ。 -/
def Branch.record (b : Branch) (e : Branch.Event) : Branch :=
  { b with history := b.history ++ [e] }

/-! ## ブランチの決まり -/

/-- 分かれ元を持つのは、幹でないブランチだけ。幹は、どこからも分かれない。 -/
def Branch.Rooted (b : Branch) : Prop :=
  b.role = .trunk ↔ b.origin = none

/-- 閉じた後は、何も積まない。閉じる出来事があれば、それが最後の出来事である。 -/
def Branch.ClosedLast (b : Branch) : Prop :=
  ∀ hs es, b.history = hs ++ .close :: es → es = []

/-- ブランチ保護。幹は、PR のマージ以外では変更を入れない。アップデート・上への取り込み・閉じるを持たない。 -/
def Branch.Protected (b : Branch) : Prop :=
  b.role = .trunk → ∀ e ∈ b.history, e.IsMerge

/-- 決まりに従う。 -/
def Branch.WellFormed (b : Branch) : Prop :=
  b.Rooted ∧ b.ClosedLast ∧ b.Protected

/-- 保護されたブランチの履歴は、子の PR のマージだけなので、出来事を当てることと、PR を順にマージすることは一致する。 -/
theorem Artifact.replay_eq_mergeAll (a : Artifact) {es : List Branch.Event} (h : ∀ e ∈ es, e.IsMerge) :
    a.replay es = a.mergeAll (es.filterMap fun
      | .merge p => some p
      | _ => none) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | merge p => exact ih _ fun e he => h e (List.mem_cons_of_mem _ he)
    | update _ _ => exact absurd (h _ (List.mem_cons_self ..)) id
    | integrate => exact absurd (h _ (List.mem_cons_self ..)) id
    | close => exact absurd (h _ (List.mem_cons_self ..)) id

/-- 幹の今の成果物は、最初の成果物に、子の PR を順にマージしたもの。 -/
theorem Branch.artifact_eq_mergeAll {b : Branch} (hp : b.Protected) (ht : b.role = .trunk) :
    b.artifact = b.start.mergeAll b.merged :=
  b.start.replay_eq_mergeAll (hp ht)

/-- 閉じたブランチに積めるのは、何もない。閉じた後に出来事を積むと、決まりに従わない。 -/
theorem Branch.not_closedLast_record_of_closed {b : Branch} (hc : b.Closed) (e : Branch.Event) :
    ¬(b.record e).ClosedLast := by
  intro h
  obtain ⟨hs, es, hb⟩ := List.append_of_mem hc
  have := h hs (es ++ [e]) (by simp [Branch.record, hb])
  simp at this

/-! ## リポジトリ -/

/-- リポジトリ状態。幹（main）と、幹でないブランチと、作られたすべての Issue と PR を持つ。
今の成果物も、Issue と PR の状態も持たず、幹の履歴から求める。状態を別に持つと、履歴と食い違い得るため。 -/
structure Repository where
  main : Branch                    -- 幹
  branches : List Branch           -- 幹でないブランチ
  issues : List Issue              -- 作られたすべてのIssue
  pullRequests : List PullRequest  -- 作られたすべてのPR

/-- 名前でブランチを引く。幹も含める。 -/
def Repository.branch? (s : Repository) (name : String) : Option Branch :=
  (s.main :: s.branches).find? (·.name = name)

/-- 分かれ元から分かれている。幹でないブランチは、分かれ元のブランチがあり、その時点の成果物から分かれた。 -/
def Repository.Forked (s : Repository) (b : Branch) : Prop :=
  ∀ o, b.origin = some o → ∃ ob, s.branch? o.branch = some ob ∧ o.point ≤ ob.history.length ∧
    b.start = ob.artifactAt o.point

/-- 決まりに従う。幹は main 一つで、どのブランチも決まりに従い、分かれ元から分かれている。 -/
def Repository.WellFormed (s : Repository) : Prop :=
  s.main.role = .trunk ∧ s.main.WellFormed ∧
    ∀ b ∈ s.branches, b.role ≠ .trunk ∧ b.WellFormed ∧ s.Forked b

/-- 今の成果物（main） -/
def Repository.artifact (s : Repository) : Artifact :=
  s.main.artifact

/-- 一貫している -/
def Repository.Consistent (s : Repository) : Prop :=
  s.main.Consistent

/-- マージされた。main のマージの履歴に含まれる。 -/
def Repository.Merged (s : Repository) (p : PullRequest) : Prop :=
  p ∈ s.main.merged.map (·.1)

/-- 決まりに従うリポジトリの今の成果物は、最初の成果物に、main の子の PR を順にマージしたもの。 -/
theorem Repository.artifact_eq_mergeAll {s : Repository} (h : s.WellFormed) :
    s.artifact = s.main.start.mergeAll s.main.merged :=
  Branch.artifact_eq_mergeAll h.2.1.2.2 h.1

/-- 成果物 `a` からPRを順にマージする間に、Issue `i` に応えて範囲を届けたPRがある。 -/
def Artifact.ResolvesAlong (a : Artifact) (i : Issue) : List PullRequest.Approved → Prop
  | [] => False
  | p :: ps => (p.1.issue = i ∧ p.1.Applicable a ∧ p.1.Delivers) ∨ p.1.result.ResolvesAlong i ps

/-- 解決された。main のマージの履歴の中に、その時点の成果物でIssueに応えて範囲を届けたPRがある。
PRは承認されてマージされ、承認は範囲の変更を認めることでもあるので、範囲を変えていても解決とみなす。 -/
def Repository.Resolved (s : Repository) (i : Issue) : Prop :=
  s.main.start.ResolvesAlong i s.main.merged

/-- 開いているPR -/
def Repository.OpenPullRequest (s : Repository) (p : PullRequest) : Prop :=
  p ∈ s.pullRequests ∧ ¬s.Merged p

/-- 開いているIssue -/
def Repository.OpenIssue (s : Repository) (i : Issue) : Prop :=
  i ∈ s.issues ∧ ¬s.Resolved i

end Knowledge.Development
