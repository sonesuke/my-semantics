import Knowledge.Development.Repository.Model

/-! # 作業の記録のモデル

リポジトリの作業を測るための観測の記録。仕事の一片ごとに、どの役割の仕事を、どのモデルが、いつからいつまでして、結果どうなったかと、
その間の出来事を時刻つきで持つ。役割の任免を変えた時点も持つ。

記録はリポジトリの外に置く。`Repository` はこの記録を持たず、リポジトリの決まりも承認もこの記録を読まない（このファイルを読み込む宣言は、
リポジトリの側にない）。取り返しのつかなさは、記録があってもなくても変わらない。記録は測るためだけに使い、承認の条件にしない。
リポジトリの記録（Issue・PR・承認・取り込み・デプロイ）とは、ID（`Activity.Ref`）で結ぶ。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts)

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
記録の値を持たず ID で指すのは、記録をリポジトリの外に置き、リポジトリの記録の写しを持たないため。 -/
inductive Activity.Ref where
  | issue (number : Nat)                 -- Issue の番号
  | pullRequest (number : Nat)           -- PR の番号
  | approval (index : Nat)               -- 承認の記録（`Repository.approvals`）の位置
  | merge (branch : String) (point : Nat) -- ブランチの名前と、その履歴の位置
  | deployment (index : Nat)             -- デプロイの記録（`Repository.deployments`）の位置

/-- 番号の引き先。このモデルの Issue と PR は番号を持たないので、番号から引く対応を外から与える。 -/
structure Activity.Ids where
  issue : Nat → Option Issue                -- 番号の Issue
  pullRequest : Nat → Option AnyPullRequest -- 番号の PR

/-- ID が、リポジトリの記録を指している。Issue は閉じるとリポジトリ状態から外れるので、番号が引けることだけを問う。 -/
def Activity.Ref.Resolves (s : Repository) (ids : Activity.Ids) : Activity.Ref → Prop
  | .issue n => (ids.issue n).isSome
  | .pullRequest n => ∃ p, ids.pullRequest n = some p ∧ p ∈ s.pullRequests
  | .approval k => k < s.approvals.length
  | .merge b n => ∃ br, s.branch? b = some br ∧ n ≤ br.history.length
  | .deployment k => k < s.deployments.length

/-- `s` の記録が `s'` にも残っている。PR は消えず、承認とデプロイの記録は後ろに積まれ、名前で引けたブランチは、履歴を後ろに伸ばして残る。 -/
def Repository.KeepsRecords (s s' : Repository) : Prop :=
  (∀ p ∈ s.pullRequests, p ∈ s'.pullRequests) ∧ s.approvals <+: s'.approvals ∧ s.deployments <+: s'.deployments ∧
    ∀ b br, s.branch? b = some br → ∃ br', s'.branch? b = some br' ∧ br.history <+: br'.history

/-- リポジトリの記録が残る限り、一度結べた ID は結べたままである。記録を測り直しても、指す先が消えない。 -/
theorem Activity.Ref.Resolves.keep {s s' : Repository} {ids : Activity.Ids} (h : s.KeepsRecords s')
    {r : Activity.Ref} (hr : r.Resolves s ids) : r.Resolves s' ids := by
  obtain ⟨hp, ha, hd, hb⟩ := h
  cases r with
  | issue n => exact hr
  | pullRequest n =>
    obtain ⟨p, hn, hm⟩ := hr
    exact ⟨p, hn, hp p hm⟩
  | approval k => exact Nat.lt_of_lt_of_le hr ha.length_le
  | merge b n =>
    obtain ⟨br, hbr, hn⟩ := hr
    obtain ⟨br', hbr', hh⟩ := hb b br hbr
    exact ⟨br', hbr', Nat.le_trans hn hh.length_le⟩
  | deployment k => exact Nat.lt_of_lt_of_le hr hd.length_le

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
  | started                                          -- 着手
  | pullRequestOpened (number : Nat)                 -- PR を出した
  | reviewed (number : Nat) (verdict : Activity.Verdict) -- 審査の結果
  | asked                                            -- 本人への問い
  | replied                                          -- 本人からの返事

/-- 出来事が指すリポジトリの記録。 -/
def Activity.Event.Kind.refs : Activity.Event.Kind → List Activity.Ref
  | .pullRequestOpened n => [.pullRequest n]
  | .reviewed n _ => [.pullRequest n]
  | _ => []

/-- 時刻つきの出来事。 -/
structure Activity.Event where
  time : Activity.Time    -- 起きた時刻
  kind : Activity.Event.Kind -- 種類

/-- 仕事の一片。終わっていない仕事は、終わりの時刻を持たない。 -/
structure Activity.Work where
  role : Activity.Role              -- 役割
  model : Activity.Model            -- モデル
  start : Activity.Time             -- 開始の時刻
  finish : Option Activity.Time     -- 終了の時刻
  outcome : Activity.Outcome        -- 結果
  subjects : List Activity.Ref      -- 向き合ったリポジトリの記録
  events : List Activity.Event      -- 出来事（古い順）

/-- 仕事の一片が指すリポジトリの記録。向き合った記録と、出来事が指す記録。 -/
def Activity.Work.refs (w : Activity.Work) : List Activity.Ref :=
  w.subjects ++ w.events.flatMap (·.kind.refs)

/-- 時刻が、仕事の一片の開始から終了までにある。終わっていなければ、開始より後ならよい。 -/
def Activity.Work.During (w : Activity.Work) (t : Activity.Time) : Prop :=
  w.start ≤ t ∧ ∀ f, w.finish = some f → t ≤ f

/-- 記録してよい仕事の一片（条件の段）。開始は終了より後でなく、出来事はその間に古い順に並び、終わっていない仕事の結果は未完である。
測るときに時刻の前後を信じられるよう、食い違う記録は受け入れない。 -/
def Activity.Work.Recordable : Activity.Work → Prop :=
  Accepts fun w => (∀ f, w.finish = some f → w.start ≤ f) ∧ (∀ e ∈ w.events, w.During e.time) ∧
    w.events.Pairwise (fun a b => a.time ≤ b.time) ∧ (w.finish = none → w.outcome = .unfinished)

/-! ## 任免 -/

/-- 任免を変えた時点。ある役割を、どのモデルからどのモデルへ変えたか。初めて任じたときは、前のモデルがない。 -/
structure Activity.Appointment where
  time : Activity.Time           -- 変えた時刻
  role : Activity.Role           -- 役割
  before : Option Activity.Model -- 前のモデル
  after : Activity.Model         -- 後のモデル

/-- 観測の記録。リポジトリの外に置く。 -/
structure Activity.Log where
  works : List Activity.Work               -- 仕事の一片
  appointments : List Activity.Appointment -- 任免を変えた時点（古い順）

/-- 時刻 `t` にその役割を任されていたモデル。それまでの最後の任免の、後のモデル。 -/
def Activity.Log.modelAt (l : Activity.Log) (r : Activity.Role) (t : Activity.Time) : Option Activity.Model :=
  ((l.appointments.filter fun a => a.role = r ∧ a.time ≤ t).getLast?).map (·.after)

/-- 任免を変えた時点を末尾に積む。 -/
def Activity.Log.appoint (l : Activity.Log) (a : Activity.Appointment) : Activity.Log :=
  { l with appointments := l.appointments ++ [a] }

/-- 仕事の一片を積む。 -/
def Activity.Log.record (l : Activity.Log) (w : Activity.Work) : Activity.Log :=
  { l with works := l.works ++ [w] }

/-- 任免を変えた時点から後は、その役割を後のモデルが任されている。任免の前後で比べるための区切りになる。 -/
theorem Activity.Log.modelAt_appoint (l : Activity.Log) (a : Activity.Appointment) {t : Activity.Time}
    (ht : a.time ≤ t) : (l.appoint a).modelAt a.role t = some a.after := by
  simp [Activity.Log.modelAt, Activity.Log.appoint, List.filter_append, ht]

/-- 任免を変える前の時刻では、任されていたモデルは変わらない。 -/
theorem Activity.Log.modelAt_appoint_of_lt (l : Activity.Log) (a : Activity.Appointment) (r : Activity.Role)
    {t : Activity.Time} (ht : t < a.time) : (l.appoint a).modelAt r t = l.modelAt r t := by
  have : ¬ a.time ≤ t := Nat.not_le_of_lt ht
  simp [Activity.Log.modelAt, Activity.Log.appoint, List.filter_append, this]

/-- ほかの役割の任免では、任されていたモデルは変わらない。 -/
theorem Activity.Log.modelAt_appoint_of_ne (l : Activity.Log) (a : Activity.Appointment) {r : Activity.Role}
    (hr : a.role ≠ r) (t : Activity.Time) : (l.appoint a).modelAt r t = l.modelAt r t := by
  simp [Activity.Log.modelAt, Activity.Log.appoint, List.filter_append, hr]

/-- 記録してよい観測の記録（条件の段）。どの仕事の一片も記録してよく、任免は古い順に並び、前のモデルはその役割の直前の任免の後のモデルで、
仕事をしたモデルは、開始の時刻にその役割を任されていたモデルである（任免の記録がまだなければ問わない）。 -/
def Activity.Log.Recordable : Activity.Log → Prop :=
  Accepts fun l => (∀ w ∈ l.works, w.Recordable) ∧
    l.appointments.Pairwise (fun a b => a.time ≤ b.time) ∧
    (∀ pre a post, l.appointments = pre ++ a :: post →
      a.before = ((pre.filter fun b => b.role = a.role).getLast?).map (·.after)) ∧
    ∀ w ∈ l.works, ∀ m, l.modelAt w.role w.start = some m → w.model = m

/-- 観測の記録が、リポジトリの記録と結べている。どの仕事の一片が指す ID も、リポジトリの記録を指す。
結べていることは、測るときに記録を突き合わせる前提で、リポジトリの側の決まりではない。 -/
def Activity.Log.Linked (l : Activity.Log) (s : Repository) (ids : Activity.Ids) : Prop :=
  ∀ w ∈ l.works, ∀ r ∈ w.refs, r.Resolves s ids

/-- 結べている記録に、結べている仕事の一片を積んでも、結べている。 -/
theorem Activity.Log.Linked.record {l : Activity.Log} {s : Repository} {ids : Activity.Ids}
    (hl : l.Linked s ids) {w : Activity.Work} (hw : ∀ r ∈ w.refs, r.Resolves s ids) :
    (l.record w).Linked s ids := by
  intro v hv r hr
  simp only [Activity.Log.record, List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hl v hv r hr
  · exact hw r hr

/-- リポジトリの記録が残る限り、結べている記録は結べたままである。 -/
theorem Activity.Log.Linked.keep {l : Activity.Log} {s s' : Repository} {ids : Activity.Ids}
    (hl : l.Linked s ids) (h : s.KeepsRecords s') : l.Linked s' ids :=
  fun w hw r hr => (hl w hw r hr).keep h

/-! ## 検算 -/

private def Activity.Example.opus : Activity.Model := ⟨"anthropic", "claude-opus"⟩
private def Activity.Example.sonnet : Activity.Model := ⟨"anthropic", "claude-sonnet"⟩

/-- 開発者を 10 で任じ、20 で替えた記録。 -/
private def Activity.Example.log : Activity.Log :=
  ({ works := [], appointments := [] } : Activity.Log)
    |>.appoint ⟨10, .developer, none, Activity.Example.opus⟩
    |>.appoint ⟨20, .developer, some Activity.Example.opus, Activity.Example.sonnet⟩

/-- 替える前は前のモデル、替えた後は後のモデルが任されている。任じる前は、どのモデルでもない。 -/
example : Activity.Example.log.modelAt .developer 15 = some Activity.Example.opus := by rfl
example : Activity.Example.log.modelAt .developer 25 = some Activity.Example.sonnet := by rfl
example : Activity.Example.log.modelAt .developer 5 = none := by rfl
example : Activity.Example.log.modelAt .pullRequestApprover 25 = none := by rfl

/-- 終わっていない仕事の結果を「通った」とした記録は、受け入れない。 -/
example : ¬ Activity.Work.Recordable
    ⟨.developer, Activity.Example.opus, 10, none, .passed, [.issue 452], []⟩ := by
  intro ⟨_, _, _, h⟩
  exact absurd (h rfl) (by decide)

/-- 開始より前の出来事を持つ記録は、受け入れない。 -/
example : ¬ Activity.Work.Recordable
    ⟨.developer, Activity.Example.opus, 10, some 30, .passed, [], [⟨5, .started⟩]⟩ := by
  intro ⟨_, h, _⟩
  exact absurd (h _ (List.mem_singleton_self _)).1 (by decide)

/-- 着手・PR を出した・承認と古い順に並び、開始から終了までにある記録は、受け入れる。 -/
example : Activity.Work.Recordable
    ⟨.developer, Activity.Example.opus, 10, some 30, .passed, [.issue 452],
      [⟨10, .started⟩, ⟨20, .pullRequestOpened 456⟩, ⟨30, .reviewed 456 .approved⟩]⟩ := by
  refine ⟨fun f hf => ?_, fun e he => ?_, by decide, fun h => nomatch h⟩
  · cases hf; decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    refine ⟨?_, fun f hf => ?_⟩ <;> (try cases hf) <;> rcases he with rfl | rfl | rfl <;> decide

end Knowledge.Development
