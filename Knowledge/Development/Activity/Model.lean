import Knowledge.Development.Repository.Model

/-! # 作業の記録のモデル

リポジトリの作業を測るための記録。仕事の一片ごとに、どの役割の仕事を、どのモデルが、いつからいつまでして、結果どうなったかと、
その間の出来事を時刻つきで持つ。役割の任免を変えた時点も持つ。

記録はリポジトリの外に置く。`Repository` はこの記録を持たず、リポジトリの決まりも承認もこの記録を読まない（このファイルを読み込む宣言は、
リポジトリの側にない）。取り返しのつかなさは、記録があってもなくても変わらない。記録は測るためだけに使い、承認の条件にしない。
リポジトリの記録（Issue・PR・承認・取り込み・デプロイ）とは、ID（`Activity.Ref`）で結ぶ。 -/

namespace Knowledge.Development

/-! ## 誰が、どのモデルで -/

/-- 時刻。一つの時計で読んだ時点で、大きいほど後。時間帯（平日・休日、朝・昼・夜間）は、時刻から求めるので別に持たない。 -/
abbrev Activity.Time := Nat

/-- 仕事をした役割。役割の中身は、それぞれの役割の概念が持ち、ここでは名前で区別するだけにする。
記録を役割の型で持たないのは、記録が測るためだけのもので、役割の決まりを記録に持ち込まないため。 -/
inductive Activity.Role where
  | requestor           -- Requestor
  | projectManager      -- プロジェクトマネージャー
  | developer           -- 開発者
  | pullRequestApprover -- PR の承認者
  | reviewer            -- 審査者
  | deployApprover      -- デプロイの承認者
  | repositoryReporter  -- リポジトリ報告者
  deriving DecidableEq, Repr

/-- 仕事をしたモデル。同じ名前のモデルがプロバイダーごとにあり得るので、組で持つ。 -/
structure Activity.Model where
  provider : String -- プロバイダー
  name : String     -- モデル名
  deriving DecidableEq, Repr

/-! ## リポジトリの記録との結び -/

/-- リポジトリの記録の ID。Issue と PR は番号で、承認とデプロイは記録の並びの位置で、取り込みはブランチの名前と履歴の位置で指す。
位置は、どれも先頭を 0 とする。取り込みの位置は、その取り込みの出来事（`Branch.Event.merge`）そのものの位置で、
それまでの出来事の数（`Repository.Deployment.point` の数え方）ではない。
記録の値を持たず ID で指すのは、記録をリポジトリの外に置き、リポジトリの記録の写しを持たないため。 -/
inductive Activity.Ref where
  | issue (number : Nat)                  -- Issue の番号
  | pullRequest (number : Nat)            -- PR の番号
  | approval (index : Nat)                -- 承認の記録（`Repository.approvals`）の位置
  | merge (branch : String) (index : Nat) -- ブランチの名前と、その履歴での取り込みの出来事の位置
  | deployment (index : Nat)              -- デプロイの記録（`Repository.deployments`）の位置

/-- 番号の引き先。このモデルの Issue と PR は番号を持たないので、番号から引く対応を外から与える。 -/
structure Activity.Ids where
  issue : Nat → Option Issue                -- 番号の Issue
  pullRequest : Nat → Option AnyPullRequest -- 番号の PR

/-- ID が、リポジトリの記録を指している。Issue は閉じるとリポジトリ状態から外れるので、番号が引けることだけを問う。
取り込みは、指す位置に取り込みの出来事があることを問い、ブランチがあるだけでは結べたことにしない。 -/
def Activity.Ref.Resolves (s : Repository) (ids : Activity.Ids) : Activity.Ref → Prop
  | .issue n => (ids.issue n).isSome
  | .pullRequest n => ∃ p, ids.pullRequest n = some p ∧ p ∈ s.pullRequests
  | .approval k => k < s.approvals.length
  | .merge b k => ∃ br, s.branch? b = some br ∧ ∃ e, br.history[k]? = some e ∧ e.IsMerge
  | .deployment k => k < s.deployments.length

/-! ## 仕事の一片と出来事 -/

/-- 仕事の一片の結果。 -/
inductive Activity.Outcome where
  | passed     -- 通った
  | returned   -- 差し戻された
  | discarded  -- 破棄
  | unfinished -- 未完
  deriving DecidableEq, Repr

/-- 審査の結果。 -/
inductive Activity.Verdict where
  | approved -- 承認
  | returned -- 差し戻し
  deriving DecidableEq, Repr

/-- 出来事の種類。PR を出したことと審査の結果は、どの PR かを番号で持つ。 -/
inductive Activity.Event.Kind where
  | started                                              -- 着手
  | pullRequestOpened (number : Nat)                     -- PR を出した
  | reviewed (number : Nat) (verdict : Activity.Verdict) -- 審査の結果
  | asked                                                -- 本人への問い
  | replied                                              -- 本人からの返事

/-- 出来事が指すリポジトリの記録。 -/
def Activity.Event.Kind.refs : Activity.Event.Kind → List Activity.Ref
  | .pullRequestOpened n => [.pullRequest n]
  | .reviewed n _ => [.pullRequest n]
  | _ => []

/-- 時刻つきの出来事。 -/
structure Activity.Event where
  time : Activity.Time       -- 起きた時刻
  kind : Activity.Event.Kind -- 種類

/-- 仕事の一片。終わっていない仕事は、終わりの時刻を持たない。 -/
structure Activity.Work where
  role : Activity.Role          -- 役割
  model : Activity.Model        -- モデル
  start : Activity.Time         -- 開始の時刻
  finish : Option Activity.Time -- 終了の時刻
  outcome : Activity.Outcome    -- 結果
  subjects : List Activity.Ref  -- 向き合ったリポジトリの記録
  events : List Activity.Event  -- 出来事（古い順）

/-- 仕事の一片が指すリポジトリの記録。向き合った記録と、出来事が指す記録。 -/
def Activity.Work.refs (w : Activity.Work) : List Activity.Ref :=
  w.subjects ++ w.events.flatMap (·.kind.refs)

/-! ## 任免 -/

/-- 任免を変えた時点。ある役割を、どのモデルからどのモデルへ変えたか。初めて任じたときは、前のモデルがない。 -/
structure Activity.Appointment where
  time : Activity.Time           -- 変えた時刻
  role : Activity.Role           -- 役割
  before : Option Activity.Model -- 前のモデル
  after : Activity.Model         -- 後のモデル

/-- 作業の記録。リポジトリの外に置く。 -/
structure Activity.Log where
  works : List Activity.Work               -- 仕事の一片
  appointments : List Activity.Appointment -- 任免を変えた時点（古い順）

/-- 作業の記録が、リポジトリの記録と結べている。どの仕事の一片が指す ID も、リポジトリの記録を指す。
結べていることは、測るときに記録を突き合わせる前提で、リポジトリの側の決まりではない。 -/
def Activity.Log.Linked (l : Activity.Log) (s : Repository) (ids : Activity.Ids) : Prop :=
  ∀ w ∈ l.works, ∀ r ∈ w.refs, r.Resolves s ids

/-! ## 検算 -/

/-- 出来事が指す記録は、PR を出したことと審査の結果の PR だけである。 -/
example : (Activity.Work.refs ⟨.developer, ⟨"anthropic", "claude-opus"⟩, 10, some 30, .passed, [.issue 452],
    [⟨10, .started⟩, ⟨20, .pullRequestOpened 456⟩, ⟨25, .asked⟩, ⟨30, .reviewed 456 .approved⟩]⟩).length = 3 := by
  rfl

end Knowledge.Development
