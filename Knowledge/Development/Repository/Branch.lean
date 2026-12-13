import Knowledge.Development.Artifact.Correctness
import Knowledge.Development.PullRequest.Model

/-! # ブランチのモデル

ブランチは、役割・分かれ元・出来事の履歴を持つ。main もブランチの一つ（幹）である。
ブランチは Issue に依存しない。どの Issue のためのブランチかは、ブランチの側では持たない。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts)

/-- ブランチの役割。途中では変わらない。変えたいときは、ブランチを切り直す。
役割によって、分かれ元を持つか、閉じるかが変わるため、ブランチの一生を通じて一つに決める。 -/
inductive Branch.Role where
  | trunk             -- 幹。main。分かれ元を持たない
  | longIntegration   -- 長命の統合。develop のように、子の PR を受け続け、閉じなくてよい
  | shortIntegration  -- 短命の統合。子の PR を集め、上へ取り込んで閉じる
  | work              -- 作業。ファイルの変更を積み、PR で上へ取り込んで閉じる
  deriving DecidableEq

/-- 短命の役割。上へ取り込まれたら閉じる。 -/
def Branch.Role.shortLived : Branch.Role → Bool
  | .shortIntegration | .work => true
  | .trunk | .longIntegration => false

/-- 分かれ元。どのブランチの、どの時点（出来事の数）から分かれたか。 -/
structure Branch.Origin where
  branch : String  -- 分かれ元のブランチの名前
  point : Nat      -- 分かれた時点（分かれ元の履歴の、先頭からの出来事の数）

/-- 子の PR が入れる中身。いつもの PR はファイルの変更を、親の PR は子のブランチの今の成果物を入れる。
どちらも、承認された PR を持つので、入れた先のブランチの履歴から、応えた Issue が分かる。
親の PR はブランチを名前で指すので、成果物は、承認を実行するときにリポジトリから引いて添える（`Repository.incoming?`）。 -/
inductive Branch.Incoming where
  | change (p : PullRequest.Approved)                           -- いつもの PR。承認されたファイルの変更
  | parent (p : ParentPullRequest.Approved) (result : Artifact)  -- 親の PR。承認された親の PR と、出し元のブランチの今の成果物

/-- 入れた後の成果物。 -/
def Branch.Incoming.result : Branch.Incoming → Artifact
  | .change p => p.1.result
  | .parent _ r => r

/-- 入れた中身が応えた Issue。いつもの PR なら leaf の Issue、親の PR なら親 Issue。 -/
def Branch.Incoming.issue : Branch.Incoming → Issue
  | .change p => p.1.issue
  | .parent p _ => p.1.issue

/-- 入れた中身が、応えた Issue に答えている。いつもの PR なら、その Issue を解決する。
親の PR なら、その親 Issue の要件が、入れた成果物で成り立つ。 -/
def Branch.Incoming.Answers : Branch.Incoming → Prop
  | .change p => p.1.Resolves
  | .parent p r => ∀ q ∈ p.1.issue.requirements, q.Holds r

/-- 成果物 `a` が、入れた中身を外していない。いつもの PR なら、その要件が `a` に取り込まれたまま。
親の PR なら、その親 Issue の要件が `a` で成り立つ。 -/
def Branch.Incoming.Kept (a : Artifact) : Branch.Incoming → Prop
  | .change p => ∀ r ∈ p.1.result.spec.requirements, r ∈ a.spec.requirements
  | .parent p _ => ∀ q ∈ p.1.issue.requirements, q.Holds a

/-- ブランチの出来事。履歴は、これを古い順に並べたもの。 -/
inductive Branch.Event where
  | merge (m : Branch.Incoming)              -- 子の PR のマージ。成果物は、入れた中身の結果になる
  | update (source : String) (point : Nat) (result : Artifact)  -- アップデート。取り込み元（ふつうは分かれ元）の、その時点までを取り込む（PR なし）。成果物は衝突の解消を含めた結果になる
  | integrate                                 -- 上への取り込み。PR で分かれ元へ入れた。このブランチの成果物は変わらない
  | close                                     -- 閉じる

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
  | .merge m => m.result
  | .update _ _ r => r
  | .integrate => a
  | .close => a

/-- 成果物 `a` に、出来事を順に当てた成果物。 -/
def Artifact.replay (a : Artifact) : List Branch.Event → Artifact
  | [] => a
  | e :: es => (e.apply a).replay es

/-- 出来事が一貫している。いつもの PR は、どれもその時点の成果物に適用可能である。
正しさは求めない。逸脱の理由は PR が必ず示し、受け入れるかは承認で判断する。 -/
def Artifact.Replayable (a : Artifact) : List Branch.Event → Prop
  | [] => True
  | e :: es => (∀ p, e = .merge (.change p) → p.1.Applicable a) ∧ (e.apply a).Replayable es

/-- 子の PR のマージである。 -/
def Branch.Event.IsMerge : Branch.Event → Prop
  | .merge _ => True
  | _ => False

/-- いつもの PR のマージなら、その PR。 -/
def Branch.Event.change? : Branch.Event → Option PullRequest.Approved
  | .merge (.change p) => some p
  | _ => none

/-- ブランチの今の成果物。分かれた時点の成果物に、出来事を順に当てたもの。
子の Issue が済んだか・Blocked かは、この成果物に対して決まる。 -/
def Branch.artifact (b : Branch) : Artifact :=
  b.start.replay b.history

/-- ある時点（先頭からの出来事の数）の、ブランチの成果物。分かれ元も PR の作った時点の成果物も、この時点の成果物から決まる。 -/
def Branch.artifactAt (b : Branch) (n : Nat) : Artifact :=
  b.start.replay (b.history.take n)

/-- いつもの PR のマージの履歴（古い順）。 -/
def Branch.merged (b : Branch) : List PullRequest.Approved :=
  b.history.filterMap Branch.Event.change?

/-- 子の PR が入れた中身の履歴（古い順）。いつもの PR も、親の PR も含む。 -/
def Branch.incomings (b : Branch) : List Branch.Incoming :=
  b.history.filterMap fun
    | .merge m => some m
    | _ => none

/-- いつもの PR のマージは、入れた中身の履歴にある。 -/
theorem Branch.change_mem_incomings {b : Branch} {p : PullRequest.Approved} (h : p ∈ b.merged) :
    .change p ∈ b.incomings := by
  simp only [Branch.merged, List.mem_filterMap] at h
  obtain ⟨e, he, hp⟩ := h
  simp only [Branch.incomings, List.mem_filterMap]
  refine ⟨e, he, ?_⟩
  cases e with
  | merge m => cases m <;> simp_all [Branch.Event.change?]
  | _ => simp [Branch.Event.change?] at hp

/-- 閉じた。履歴に、閉じる出来事がある。 -/
def Branch.Closed (b : Branch) : Prop :=
  .close ∈ b.history

/-- ブランチの履歴が一貫している。どのいつもの PR も、その時点のブランチの成果物に適用可能である。 -/
def Branch.Consistent : Branch → Prop :=
  Accepts fun b => b.start.Replayable b.history

/-- 出来事を一つ積んだブランチ。 -/
def Branch.record (b : Branch) (e : Branch.Event) : Branch :=
  { b with history := b.history ++ [e] }

/-! ## 衝突の解消

アップデートで衝突を解くと、取り込んだブランチに、どの子の PR にもない中身が入る。この解消は、取り込んだブランチの変更で、
git の性質どおり、そのブランチの PR が承認する。 -/

/-- 衝突の解消。アップデートの結果の並び（古い順）。 -/
def Branch.resolutions (b : Branch) : List Artifact :=
  b.history.filterMap fun
    | .update _ _ r => some r
    | _ => none

/-- 解消が健全。どのアップデートの結果も、それより先にマージしたいつもの PR の要件を外さず、正しい。 -/
def Branch.ResolutionsSound (b : Branch) : Prop :=
  ∀ hs src n r es, b.history = hs ++ .update src n r :: es →
    (∀ p ∈ hs.filterMap Branch.Event.change?, ∀ q ∈ p.1.result.spec.requirements, q ∈ r.spec.requirements) ∧ r.Correct

/-- アップデートのないブランチには、解消がない。解消が健全かは、問うまでもない。 -/
theorem Branch.resolutionsSound_of_no_update {b : Branch} (h : ∀ src n r, .update src n r ∉ b.history) :
    b.ResolutionsSound := by
  intro hs src n r es he
  exact absurd (by simp [he]) (h src n r)

/-- 最後にいつもの PR をマージしたなら、その PR の結果が、その時点の成果物である。 -/
theorem Artifact.replay_append_change (a : Artifact) (es : List Branch.Event) (p : PullRequest.Approved) :
    a.replay (es ++ [.merge (.change p)]) = p.1.result := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih _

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

/-- 決まりに従う。幹だけが分かれ元を持たず（`Branch.Rooted`）、閉じた後は何も積まず（`Branch.ClosedLast`）、
幹には PR のマージ以外で変更を入れない（`Branch.Protected`）。条件の段で、破れば受け入れない。 -/
def Branch.WellFormed : Branch → Prop :=
  Accepts fun b => b.Rooted ∧ b.ClosedLast ∧ b.Protected

/-- 閉じたブランチに積めるのは、何もない。閉じた後に出来事を積むと、決まりに従わない。 -/
theorem Branch.not_closedLast_record_of_closed {b : Branch} (hc : b.Closed) (e : Branch.Event) :
    ¬(b.record e).ClosedLast := by
  intro h
  obtain ⟨hs, es, hb⟩ := List.append_of_mem hc
  have := h hs (es ++ [e]) (by simp [Branch.record, hb])
  simp at this

end Knowledge.Development
