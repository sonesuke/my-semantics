import Knowledge.Development.Activity.Model

/-! # リポジトリの性能の測るもの

作業の記録（`Activity.Log`）から、リポジトリの性能を測るものを定める。二つのリードタイム、三つの時間、七つの待ち、
差し戻しの回数、ボトルネック、くくり。報告者は、ここに定めたものを記録から読むだけにし、解釈を足さない。

測るものは、リポジトリの決まりにも承認の条件にもしない。このファイルを読み込む宣言は、リポジトリの側にない。 -/

namespace Knowledge.Development

/-! ## 七つの待ち -/

/-- 七つの待ち。w1 から w6 は、Issue が開いてから main に届くまでを、区切りの出来事で切り分けたもの。
w7 は、ほかの待ちの途中で本人の返事を待った時間で、ほかの待ちと重なる。 -/
inductive Performance.Wait where
  | unstarted         -- w1 Issue が開いてから着手するまで
  | toPullRequest     -- w2 着手してから PR が出るまで
  | toApproval        -- w3 PR が出てから承認されるまで
  | toMerge           -- w4 承認されてから取り込まれるまで
  | toParentPullRequest -- w5 子が親のブランチに入ってから親 PR が出るまで
  | toMain            -- w6 親 PR が出てから main に届くまで
  | reply             -- w7 本人への問いを返してから返事が来るまで
  deriving DecidableEq, Repr

/-! ## 一つの Issue の流れ -/

/-- 差し戻された一回の審査。PR を出した（出し直した）時刻と、差し戻された時刻。 -/
structure Performance.Round where
  submitted : Activity.Time -- PR を出した（出し直した）時刻
  returned : Activity.Time  -- 差し戻された時刻

/-- 一つの Issue が開いてから main に届くまでの、区切りの出来事の時刻。片付いた流れだけを持つ。
差し戻しは、戻った先の工程（着手してから PR が出るまで）のやり直しとして数える。そのため、差し戻された審査を並びで持ち、
差し戻された時刻から出し直した時刻までを w2 に、出し直した時刻から次の審査の結果までを w3 に入れる。
親のブランチを持たず main に直接入れた流れは、親 PR を持たず、親 PR が出た時刻と main に届いた時刻を、取り込まれた時刻と同じにする。
入れ子の親では、直接の親の PR が出たところで w6 に移り、親の親の PR を待つ間も w6 に数える。 -/
structure Performance.Flow where
  issue : Nat                         -- Issue の番号
  pullRequest : Nat                   -- 応える PR の番号
  parentPullRequest : Option Nat      -- 親の PR の番号（親のブランチを持たなければない）
  opened : Activity.Time              -- Issue が開いた
  started : Activity.Time             -- 着手した
  rounds : List Performance.Round     -- 差し戻された審査（古い順）
  submitted : Activity.Time           -- 承認された審査に出した（出し直した）
  approved : Activity.Time            -- 承認された
  merged : Activity.Time              -- 親のブランチ（親がなければ main）に取り込まれた
  parentSubmitted : Activity.Time     -- 親 PR が出た
  reachedMain : Activity.Time         -- main に届いた
  questions : List (Activity.Time × Activity.Time) -- 本人への問いと返事の時刻

/-- 着手か差し戻しの時刻 `s` から、差し戻された審査 `rs` を経て、承認された審査に出した時刻 `last` までの、w2 の和。 -/
def Performance.Round.rework : Activity.Time → List Performance.Round → Activity.Time → Nat
  | s, [], last => last - s
  | s, r :: rs, last => (r.submitted - s) + Performance.Round.rework r.returned rs last

/-- 差し戻された審査 `rs` と、承認された審査（出した時刻 `last`、承認された時刻 `app`）の、w3 の和。 -/
def Performance.Round.review : List Performance.Round → Activity.Time → Activity.Time → Nat
  | [], last, app => app - last
  | r :: rs, last, app => (r.returned - r.submitted) + Performance.Round.review rs last app

/-- 着手か差し戻しの時刻 `s` から、差し戻された審査が時刻の順に並び、承認された審査に出した時刻 `last` に至る。 -/
def Performance.Round.Ordered : Activity.Time → List Performance.Round → Activity.Time → Prop
  | s, [], last => s ≤ last
  | s, r :: rs, last => s ≤ r.submitted ∧ r.submitted ≤ r.returned ∧ Performance.Round.Ordered r.returned rs last

/-- 時刻の順に並べば、着手か差し戻しの時刻は、承認された審査に出した時刻より後にならない。 -/
theorem Performance.Round.Ordered.le : ∀ {s : Activity.Time} {rs : List Performance.Round} {last : Activity.Time},
    Performance.Round.Ordered s rs last → s ≤ last
  | _, [], _, h => h
  | _, _ :: _, _, ⟨h1, h2, h3⟩ => by have := Performance.Round.Ordered.le h3; unfold Activity.Time at *; omega

/-- やり直しを含めても、w2 と w3 の和は、着手してから承認されるまでの時間になる。 -/
theorem Performance.Round.rework_add_review : ∀ (s : Activity.Time) (rs : List Performance.Round) (last app : Activity.Time),
    Performance.Round.Ordered s rs last → last ≤ app →
      Performance.Round.rework s rs last + Performance.Round.review rs last app = app - s
  | s, [], last, app, h, ha => by
    simp only [Performance.Round.Ordered] at h
    simp only [Performance.Round.rework, Performance.Round.review]; unfold Activity.Time at *; omega
  | s, r :: rs, last, app, ⟨h1, h2, h3⟩, ha => by
    have ih := Performance.Round.rework_add_review r.returned rs last app h3 ha
    have := h3.le
    simp only [Performance.Round.rework, Performance.Round.review]; unfold Activity.Time at *; omega

/-- 流れの区切りの出来事が、時刻の順に並ぶ。記録の決まりではなく、測るときの前提である。 -/
def Performance.Flow.Ordered (f : Performance.Flow) : Prop :=
  f.opened ≤ f.started ∧ Performance.Round.Ordered f.started f.rounds f.submitted ∧ f.submitted ≤ f.approved ∧
    f.approved ≤ f.merged ∧ f.merged ≤ f.parentSubmitted ∧ f.parentSubmitted ≤ f.reachedMain

/-- 七つの待ち。各待ちは、終わりの出来事と次の工程の始まりの出来事の、二つの時刻の差である。
w2 と w3 は、差し戻しのやり直しごとの差を足す。w7 は、問いと返事の組ごとの差を足す。 -/
def Performance.Flow.wait (f : Performance.Flow) : Performance.Wait → Nat
  | .unstarted => f.started - f.opened
  | .toPullRequest => Performance.Round.rework f.started f.rounds f.submitted
  | .toApproval => Performance.Round.review f.rounds f.submitted f.approved
  | .toMerge => f.merged - f.approved
  | .toParentPullRequest => f.parentSubmitted - f.merged
  | .toMain => f.reachedMain - f.parentSubmitted
  | .reply => (f.questions.map fun q => q.2 - q.1).sum

/-! ## 二つのリードタイム -/

/-- 作業のリードタイム。Issue が開いてから親のブランチに入るまで。親のブランチに入ると、子は済んで閉じる（`Issue.DoneAt`）。 -/
def Performance.Flow.workLeadTime (f : Performance.Flow) : Nat :=
  f.merged - f.opened

/-- 解決のリードタイム。Issue が開いてから main に届くまで（`Repository.Reaches`）。 -/
def Performance.Flow.resolutionLeadTime (f : Performance.Flow) : Nat :=
  f.reachedMain - f.opened

/-- 作業のリードタイムは、w1 から w4 の和である。 -/
theorem Performance.Flow.workLeadTime_eq {f : Performance.Flow} (h : f.Ordered) :
    f.workLeadTime = f.wait .unstarted + f.wait .toPullRequest + f.wait .toApproval + f.wait .toMerge := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  have := Performance.Round.rework_add_review _ _ _ _ h2 h3
  have := h2.le
  simp only [Performance.Flow.workLeadTime, Performance.Flow.wait]; unfold Activity.Time at *; omega

/-- 解決のリードタイムと作業のリードタイムの差は、w5 と w6 の和である。 -/
theorem Performance.Flow.resolutionLeadTime_eq {f : Performance.Flow} (h : f.Ordered) :
    f.resolutionLeadTime = f.workLeadTime + f.wait .toParentPullRequest + f.wait .toMain := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := h2.le
  simp only [Performance.Flow.resolutionLeadTime, Performance.Flow.workLeadTime, Performance.Flow.wait]
  unfold Activity.Time at *; omega

/-- w1 から w6 は、解決のリードタイムを切り分ける。そのため、リードタイムに占める割合を、w1 から w6 の間で比べられる。 -/
theorem Performance.Flow.resolutionLeadTime_eq_sum {f : Performance.Flow} (h : f.Ordered) :
    f.resolutionLeadTime = f.wait .unstarted + f.wait .toPullRequest + f.wait .toApproval + f.wait .toMerge +
      f.wait .toParentPullRequest + f.wait .toMain := by
  rw [f.resolutionLeadTime_eq h, f.workLeadTime_eq h]

/-! ## 記録との突き合わせ -/

/-- ID が、番号 `n` の Issue を指す。 -/
def Performance.refersIssue (n : Nat) : Activity.Ref → Bool
  | .issue m => m == n
  | _ => false

/-- PR `n` が差し戻された出来事。 -/
def Performance.isReturn (n : Nat) : Activity.Event.Kind → Bool
  | .reviewed m .returned => m == n
  | _ => false

/-- 返事を待っている問いの時刻 `p` から、出来事の並び（古い順）を読む。返事の前に問いが重なれば、最初の問いから一つの返事までを一つの待ちとし、
同じ返事を二度数えない。 -/
def Performance.replyWaitsFrom : Option Activity.Time → List Activity.Event → List (Activity.Time × Activity.Time)
  | _, [] => []
  | p, e :: es =>
    match e.kind with
    | .asked => Performance.replyWaitsFrom (some (p.getD e.time)) es
    | .replied =>
      match p with
      | some a => (a, e.time) :: Performance.replyWaitsFrom none es
      | none => Performance.replyWaitsFrom none es
    | _ => Performance.replyWaitsFrom p es

/-- 出来事の並び（古い順）から読む、本人への問いと返事の時刻の組。 -/
def Performance.replyWaits (es : List Activity.Event) : List (Activity.Time × Activity.Time) :=
  Performance.replyWaitsFrom none es

/-- 記録のすべての出来事。 -/
def Performance.events (l : Activity.Log) : List Activity.Event :=
  l.works.flatMap (·.events)

/-- 番号 `n` の Issue に向き合った仕事の一片。 -/
def Performance.worksOn (l : Activity.Log) (n : Nat) : List Activity.Work :=
  l.works.filter fun w => w.subjects.any (Performance.refersIssue n)

/-- PR ごとの差し戻しの回数。記録にある、PR `n` が差し戻された出来事の数。 -/
def Performance.returnCount (l : Activity.Log) (n : Nat) : Nat :=
  (Performance.events l).countP (Performance.isReturn n ·.kind)

/-- 流れが、観測の記録と合う。記録が時刻を持つ区切りの出来事は、記録から読む。
出し直しは、同じ PR を出した出来事が再び記録されたものと読む。
Issue が開いた時刻、取り込まれた時刻、main に届いた時刻は、記録が出来事として持たないので、ここでは問わない。
取り込まれた時刻と main に届いた時刻は、リポジトリの状態と結ぶ（`Performance.Flow.Ends`）。 -/
structure Performance.Flow.Agrees (f : Performance.Flow) (l : Activity.Log) : Prop where
  started : ∃ w ∈ Performance.worksOn l f.issue, (⟨f.started, .started⟩ : Activity.Event) ∈ w.events -- 着手
  submitted : ∀ t ∈ f.rounds.map (·.submitted) ++ [f.submitted],
    (⟨t, .pullRequestOpened f.pullRequest⟩ : Activity.Event) ∈ Performance.events l -- PR を出した（出し直した）
  returned : ∀ r ∈ f.rounds,
    (⟨r.returned, .reviewed f.pullRequest .returned⟩ : Activity.Event) ∈ Performance.events l -- 差し戻された
  returnCount : Performance.returnCount l f.pullRequest = f.rounds.length -- 差し戻しの回数
  approved : (⟨f.approved, .reviewed f.pullRequest .approved⟩ : Activity.Event) ∈ Performance.events l -- 承認された
  parent : match f.parentPullRequest with
    | some m => (⟨f.parentSubmitted, .pullRequestOpened m⟩ : Activity.Event) ∈ Performance.events l
    | none => f.parentSubmitted = f.merged ∧ f.reachedMain = f.merged -- 親 PR が出た
  questions : f.questions = (Performance.worksOn l f.issue).flatMap fun w => Performance.replyWaits w.events -- 問いと返事

/-- リポジトリの状態 `s` で、Issue `i` がブランチ `n` の成果物で済んでいる（`Issue.DoneAt`）。 -/
def Performance.DoneOn (s : Repository) (i : Issue) (n : String) : Prop :=
  ∃ b, s.branch? n = some b ∧ i.DoneAt b.artifact s.RefactoringMerged

/-- 二つのリードタイムの終わりの時刻が、リポジトリの状態の移り変わり `states` と合う。
取り込まれた時刻は、Issue があるブランチで済んだ（`Issue.DoneAt`）最初の時刻で、main に届いた時刻は、
Issue が済んだブランチが main に届いた（`Repository.Reaches`）最初の時刻である。
リポジトリは時刻を持たないので、`Performance.Tracks` と同じく、測るときの前提として置く。 -/
structure Performance.Flow.Ends (f : Performance.Flow) (states : Activity.Time → Repository) (ids : Activity.Ids) : Prop where
  merged : ∀ t i, ids.issue f.issue = some i → ((∃ n, Performance.DoneOn (states t) i n) ↔ f.merged ≤ t)
  reachedMain : ∀ t i, ids.issue f.issue = some i →
    ((∃ n, Performance.DoneOn (states t) i n ∧ (states t).Reaches n) ↔ f.reachedMain ≤ t)

/-- 終わりの時刻が状態と合えば、取り込まれた時刻は main に届いた時刻より後にならない。
main に届いたときには、届いたブランチで済んでいるためである。 -/
theorem Performance.Flow.Ends.merged_le {f : Performance.Flow} {states : Activity.Time → Repository}
    {ids : Activity.Ids} (h : f.Ends states ids) {i : Issue} (hi : ids.issue f.issue = some i) :
    f.merged ≤ f.reachedMain := by
  obtain ⟨n, hd, -⟩ := (h.reachedMain f.reachedMain i hi).mpr (Nat.le_refl _)
  exact (h.merged f.reachedMain i hi).mp ⟨n, hd⟩

/-! ## ボトルネック -/

/-- 流れの並びで、待ち `w` を足したもの。 -/
def Performance.waitTotal (fs : List Performance.Flow) (w : Performance.Wait) : Nat :=
  (fs.map (·.wait w)).sum

/-- ボトルネック。リードタイムに占める待ちの割合がいちばん大きい工程。割合の分母（解決のリードタイムの和）はどの待ちにも同じなので、
待ちの和で比べる。差し戻しのやり直しは、戻った先の w2 に入っている。 -/
def Performance.Bottleneck (fs : List Performance.Flow) (w : Performance.Wait) : Prop :=
  ∀ v, Performance.waitTotal fs v ≤ Performance.waitTotal fs w

/-! ## Little の法則 -/

/-- Issue が開いていた期間。開いた時刻から、解決された時刻（main に届いた時刻）の前まで。子を持つ Issue も持つ。 -/
structure Performance.Span where
  issue : Nat              -- Issue の番号
  opened : Activity.Time   -- 開いた
  resolved : Activity.Time -- 解決された

/-- 片付いた流れの、開いていた期間。 -/
def Performance.Flow.span (f : Performance.Flow) : Performance.Span :=
  ⟨f.issue, f.opened, f.reachedMain⟩

/-- 時刻 `t` に開いている。 -/
def Performance.Span.OpenAt (s : Performance.Span) (t : Activity.Time) : Prop :=
  s.opened ≤ t ∧ t < s.resolved

instance (s : Performance.Span) (t : Activity.Time) : Decidable (s.OpenAt t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- 時刻 `t` の仕掛かり。開いている Issue の数。 -/
def Performance.wip (ss : List Performance.Span) (t : Activity.Time) : Nat :=
  ss.countP fun s => decide (s.OpenAt t)

/-- 期間 `[0, T)` に開いていた長さ。 -/
def Performance.Span.lengthWithin (s : Performance.Span) (T : Activity.Time) : Nat :=
  min s.resolved T - s.opened

/-- リポジトリの状態の移り変わり `states` で、開いている Issue（`Repository.OpenIssue`）が、開いていた期間と合う。
リポジトリは時刻を持たないので、時刻ごとの状態との対応は、測るときの前提として置く。 -/
def Performance.Tracks (states : Activity.Time → Repository) (ids : Activity.Ids) (ss : List Performance.Span) : Prop :=
  ∀ t i, (states t).OpenIssue i ↔ ∃ s ∈ ss, ids.issue s.issue = some i ∧ s.OpenAt t

/-- 対応があれば、仕掛かりに数えた Issue は、その時刻の状態で開いている。 -/
theorem Performance.Tracks.openIssue {states : Activity.Time → Repository} {ids : Activity.Ids}
    {ss : List Performance.Span} (h : Performance.Tracks states ids ss) {s : Performance.Span} (hs : s ∈ ss)
    {i : Issue} (hi : ids.issue s.issue = some i) {t : Activity.Time} (ht : s.OpenAt t) : (states t).OpenIssue i :=
  (h t i).mpr ⟨s, hs, hi, ht⟩

/-- 時刻 `0` から `T` の前までで、`a` 以上 `b` 未満の時刻の数。 -/
theorem Performance.countP_range_between (a b T : Nat) :
    (List.range T).countP (fun t => decide (a ≤ t ∧ t < b)) = min b T - a := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.countP_append, ih, List.countP_singleton]
    rcases Nat.lt_or_ge T b with hb | hb
    · rw [Nat.min_eq_right (Nat.le_of_lt hb), Nat.min_eq_right hb]
      by_cases ha : a ≤ T
      · rw [show decide (a ≤ T ∧ T < b) = true from decide_eq_true ⟨ha, hb⟩]; simp only [ite_true]; omega
      · rw [show decide (a ≤ T ∧ T < b) = false from decide_eq_false (fun h => ha h.1)]
        simp only [Bool.false_eq_true, ite_false]; omega
    · rw [Nat.min_eq_left hb, Nat.min_eq_left (Nat.le_succ_of_le hb)]
      rw [show decide (a ≤ T ∧ T < b) = false from decide_eq_false (fun h => by omega)]
      simp only [Bool.false_eq_true, ite_false]; omega

/-- 期間 `[0, T)` で開いていた時刻の数は、期間の中で開いていた長さである。 -/
theorem Performance.countP_range_openAt (s : Performance.Span) (T : Nat) :
    (List.range T).countP (fun t => decide (s.OpenAt t)) = s.lengthWithin T :=
  Performance.countP_range_between s.opened s.resolved T

/-- 和の和は、和を足したもの。 -/
theorem Performance.sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- 当てはまるものを 1 として足すと、当てはまるものの数になる。 -/
theorem Performance.sum_ite (l : List Nat) (p : Nat → Bool) :
    (l.map fun x => if p x = true then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]; omega

/-- Little の法則。期間 `[0, T)` で、時刻ごとの仕掛かりを足したものは、各 Issue が期間の中で開いていた長さを足したものに等しい。 -/
theorem Performance.sum_wip (ss : List Performance.Span) (T : Nat) :
    ((List.range T).map (Performance.wip ss)).sum = (ss.map (·.lengthWithin T)).sum := by
  induction ss with
  | nil =>
    have h : Performance.wip [] = fun _ => 0 := by funext t; simp [Performance.wip]
    rw [h]; induction T with
    | zero => simp
    | succ T ih => simp [List.range_succ] at *; exact ih
  | cons s ss ih =>
    have h : Performance.wip (s :: ss) =
        fun t => Performance.wip ss t + (if (fun t => decide (s.OpenAt t)) t = true then 1 else 0) := by
      funext t; simp only [Performance.wip, List.countP_cons]
    rw [h, Performance.sum_map_add, Performance.sum_ite, Performance.countP_range_openAt, ih]
    simp only [List.map_cons, List.sum_cons]; omega

/-- Little の法則（仕掛かり ＝ スループット × 待ち）。期間 `[0, T)` に開いて解決された Issue だけなら、
仕掛かりの和は解決のリードタイムの和に等しい。両辺を `T` で割ると、平均の仕掛かりは、スループット（`fs.length / T`）と
平均の解決のリードタイム（和を `fs.length` で割ったもの）の積になる。 -/
theorem Performance.little (fs : List Performance.Flow) (T : Nat) (h : ∀ f ∈ fs, f.reachedMain ≤ T) :
    ((List.range T).map (Performance.wip (fs.map (·.span)))).sum = (fs.map (·.resolutionLeadTime)).sum := by
  rw [Performance.sum_wip, List.map_map]
  congr 1
  apply List.map_congr_left
  intro f hf
  simp [Performance.Flow.span, Performance.Span.lengthWithin, Performance.Flow.resolutionLeadTime, Nat.min_eq_left (h f hf)]

/-! ## 三つの時間とくくり -/

/-- 平日か休日か。 -/
inductive Performance.Day where
  | weekday -- 平日
  | holiday -- 休日
  deriving DecidableEq, Repr

/-- 朝・昼・夜間。 -/
inductive Performance.Period where
  | morning -- 朝
  | daytime -- 昼
  | night   -- 夜間
  deriving DecidableEq, Repr

/-- 時間帯。 -/
abbrev Performance.Band := Performance.Day × Performance.Period

/-- 時刻から時間帯を求める暦。休日と時差は外から与える。記録は時間帯を持たず、時刻から求める。 -/
abbrev Performance.Calendar := Activity.Time → Performance.Band

/-- くくり。役割 × モデル × 時間帯。 -/
abbrev Performance.Group := Activity.Role × Activity.Model × Performance.Band

/-- 仕事の一片のくくり。時間帯は、始めた時刻で決める。 -/
def Performance.group (cal : Performance.Calendar) (w : Activity.Work) : Performance.Group :=
  (w.role, w.model, cal w.start)

/-- くくり `g` に入る仕事の一片。 -/
def Performance.inGroup (l : Activity.Log) (cal : Performance.Calendar) (g : Performance.Group) : List Activity.Work :=
  l.works.filter fun w => decide (Performance.group cal w = g)

/-- 仕事の一片の経過時間。終わっていない仕事は、測る時刻 `now` までを数える。 -/
def Performance.elapsed (now : Activity.Time) (w : Activity.Work) : Nat :=
  w.finish.getD now - w.start

/-- 仕事の一片が、本人の返事を待った時間。 -/
def Performance.replyWait (w : Activity.Work) : Nat :=
  ((Performance.replyWaits w.events).map fun q => q.2 - q.1).sum

/-- 三つの時間。 -/
structure Performance.Times where
  elapsed : Nat -- 経過時間
  agent : Nat   -- agent が動いた時間
  human : Nat   -- 人が向き合った時間

/-- 仕事の一片の並びの三つの時間。どのモデルが人かは、外から与える（`human`）。
agent が動いた時間は、agent の仕事の経過時間から、本人の返事を待った時間を除いたもの。人が向き合った時間は、人の仕事の経過時間。 -/
def Performance.times (human : Activity.Model → Bool) (now : Activity.Time) (ws : List Activity.Work) : Performance.Times where
  elapsed := (ws.map (Performance.elapsed now)).sum
  agent := ((ws.filter fun w => !human w.model).map fun w => Performance.elapsed now w - Performance.replyWait w).sum
  human := ((ws.filter fun w => human w.model).map (Performance.elapsed now)).sum

/-- 本人への問いから返事までの時間を、問いの時間帯ごとに並べる。人がいたかは、線を引かずにこの並びから読む。 -/
def Performance.replyWaitsByBand (l : Activity.Log) (cal : Performance.Calendar) : List (Performance.Band × Nat) :=
  l.works.flatMap fun w => (Performance.replyWaits w.events).map fun q => (cal q.1, q.2 - q.1)

/-! ## 検算 -/

/-- 一度差し戻された流れ。開いて 2 で着手し、10 で出し、15 で差し戻され、20 で出し直し、25 で承認され、30 で親のブランチに入り、
40 で親 PR が出て、50 で main に届いた。差し戻しから出し直しまでの 5 は w2 に、出し直しから承認までの 5 は w3 に入る。 -/
example : let f : Performance.Flow := ⟨453, 460, some 461, 0, 2, [⟨10, 15⟩], 20, 25, 30, 40, 50, [(12, 14)]⟩
    f.wait .toPullRequest = 13 ∧ f.wait .toApproval = 10 ∧ f.workLeadTime = 30 ∧ f.resolutionLeadTime = 50 ∧
      f.wait .toParentPullRequest + f.wait .toMain = 20 := by
  decide

/-- 差し戻しの回数は、PR ごとに数える。 -/
example : Performance.returnCount ⟨[⟨.developer, ⟨"anthropic", "claude-opus"⟩, 0, some 30, .passed, [.issue 453],
    [⟨10, .pullRequestOpened 460⟩, ⟨15, .reviewed 460 .returned⟩, ⟨16, .reviewed 461 .returned⟩,
      ⟨20, .pullRequestOpened 460⟩, ⟨25, .reviewed 460 .approved⟩]⟩], []⟩ 460 = 1 := by decide

/-- 返事の前に問いが重なっても、最初の問いから返事までを一つの待ちとして数える。 -/
example : Performance.replyWaits [⟨1, .asked⟩, ⟨3, .asked⟩, ⟨5, .replied⟩, ⟨7, .asked⟩, ⟨8, .replied⟩] = [(1, 5), (7, 8)] := by
  decide

end Knowledge.Development
