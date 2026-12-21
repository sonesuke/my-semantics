import Knowledge.Development.Repository.Performance
import Knowledge.Development.Task.SplitCost
import Knowledge.Documentation.Model

/-! # リポジトリ報告者

リポジトリの性能の測るもの（`Repository/Performance.lean`）を、オーナーが任免を決めるために読める報告にする役割。
報告の書き手が報告者で、読者はリポジトリのオーナー一人である。

報告者は自分で判断しない。承認者が自分で判断する役割であるのと対照的に、報告者は記録から導けることだけを書く。
解釈を足すと、報告ごとに数字が変わり、単一出典が崩れる。そのため報告者は決まり（`Accepts`）を持たず、
報告はリポジトリの決まりにも承認の条件にもしない。このファイルを読み込む宣言は、リポジトリの側にも承認者の側にもない。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## オーナーの問い -/

/-- どのモデルを使うか -/
def RepositoryReporter.Question.model : Topic := ⟨"どのモデルを使うか"⟩

/-- どの役割で任せるか -/
def RepositoryReporter.Question.role : Topic := ⟨"どの役割で任せるか"⟩

/-- どの時間帯に何を任せるか -/
def RepositoryReporter.Question.band : Topic := ⟨"どの時間帯に何を任せるか"⟩

/-- どこがボトルネックか -/
def RepositoryReporter.Question.bottleneck : Topic := ⟨"どこがボトルネックか"⟩

/-- オーナーの問い。 -/
def RepositoryReporter.questions : List Topic :=
  [RepositoryReporter.Question.model, RepositoryReporter.Question.role, RepositoryReporter.Question.band,
    RepositoryReporter.Question.bottleneck]

/-! ## 報告の部分 -/

/-- 報告の部分。報告者が書かなければならないものの単位で、どれも測るもの（`Performance`）から読む。 -/
inductive RepositoryReporter.Part where
  | table        -- 役割 × モデル × 時間帯の表
  | appointments -- 任免を変えた時点
  | leadTimes    -- 二つのリードタイム
  | waits        -- 七つの待ちの内訳
  | returns      -- 差し戻しの回数
  | replies      -- 問いから返事までの時間
  deriving DecidableEq

/-- 報告の部分の並び。並びの順がそのまま節の順になる。 -/
def RepositoryReporter.parts : List RepositoryReporter.Part :=
  [.table, .appointments, .leadTimes, .waits, .returns, .replies]

/-- 部分が答える問い。速さだけで選ばないよう、モデルと役割の問いには差し戻しの回数も答える。
任免を変えた時点は、表のどのセルが任免を変える前か後かを示すので、モデルと役割の問いに答える。
ボトルネックは、リードタイムに占める待ちの割合で決まるので、リードタイムと待ちの内訳が答える。 -/
def RepositoryReporter.Part.answers : RepositoryReporter.Part → List Topic
  | .table => [RepositoryReporter.Question.model, RepositoryReporter.Question.role, RepositoryReporter.Question.band]
  | .appointments => [RepositoryReporter.Question.model, RepositoryReporter.Question.role]
  | .leadTimes => [RepositoryReporter.Question.bottleneck]
  | .waits => [RepositoryReporter.Question.bottleneck]
  | .returns => [RepositoryReporter.Question.model, RepositoryReporter.Question.role]
  | .replies => [RepositoryReporter.Question.band]

/-- どの問いにも、答える部分がある。 -/
theorem RepositoryReporter.answered :
    ∀ t ∈ RepositoryReporter.questions, ∃ x ∈ RepositoryReporter.parts, t ∈ x.answers := by
  intro t ht
  simp only [RepositoryReporter.questions, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ⟨.table, by simp [RepositoryReporter.parts], by simp [RepositoryReporter.Part.answers]⟩
  · exact ⟨.table, by simp [RepositoryReporter.parts], by simp [RepositoryReporter.Part.answers]⟩
  · exact ⟨.table, by simp [RepositoryReporter.parts], by simp [RepositoryReporter.Part.answers]⟩
  · exact ⟨.waits, by simp [RepositoryReporter.parts], by simp [RepositoryReporter.Part.answers]⟩

/-! ## オーナー -/

/-- 任免を決める目的。オーナーの問いに、答えが要る。 -/
def RepositoryReporter.purpose : Purpose where
  needs t := t ∈ RepositoryReporter.questions

/-- オーナー。報告の読者の役割で、どのモデルをどの役割でどの時間帯に任せるかを決める。読者はリポジトリのオーナー一人で、
目的も任免を決めること一つである。任免を決めるのはオーナーで、報告者ではない。 -/
def RepositoryReporter.owner : Role :=
  ⟨[RepositoryReporter.purpose], by simp⟩

/-- オーナーとして読む。 -/
def RepositoryReporter.ReadsAsOwner (R : Reader) : Prop :=
  R.role = RepositoryReporter.owner

/-! ## 報告の文書の種類 -/

/-- 部分の名前。節の見出しになる。 -/
def RepositoryReporter.Part.name : RepositoryReporter.Part → String
  | .table => "役割 × モデル × 時間帯"
  | .appointments => "任免を変えた時点"
  | .leadTimes => "リードタイム"
  | .waits => "待ちの内訳"
  | .returns => "差し戻しの回数"
  | .replies => "問いから返事までの時間"

/-- 部分の働き。部分が答える問いに、数字を表で答える。解釈を足さないので、どの働きも結論や判断を求めず、
具体的に、表のセルを短く書く。 -/
def RepositoryReporter.Part.move (x : RepositoryReporter.Part) : Move where
  name := x.name
  answers t := t ∈ x.answers
  style s := s.diction.Concrete ∧ s.format.Tabular ∧ s.format.ShortCells

/-- 報告の文書の種類。部分の働きを、部分の並びの順に並べる。どの働きも省けない。
節をまたいでは、測るものと同じ語を使い、言い直さない。 -/
def RepositoryReporter.genre : Genre where
  moves := RepositoryReporter.parts.map RepositoryReporter.Part.move
  style ss := Diction.NoRephrasing (ss.map (·.diction))

/-- 報告の文書。報告の文書の種類の文書として出し、節の並びだけを決める。 -/
def RepositoryReporter.document (sections : List Section) : Document :=
  ⟨RepositoryReporter.genre, sections⟩

/-! ## 表のセル

速さ（三つの時間）だけでは、モデルも役割も選べない。試行が少なければたまたま速く見え、軽い仕事ばかりなら速く見え、
任免を変えれば前と後が混ざる。そのため表のセルは、試行の数・重さ・差し戻しの回数を、三つの時間と並べて持つ。
セルの型がこれらを持つので、添えない表は報告の数字として作れない。 -/

/-- 任免の区切り。仕事の一片の役割の任免を、仕事を始めた時刻までに変えた回数。 -/
def RepositoryReporter.era (l : Activity.Log) (w : Activity.Work) : Nat :=
  l.appointments.countP fun a => decide (a.role = w.role ∧ a.time ≤ w.start)

/-- セルの鍵。くくり（役割 × モデル × 時間帯）と任免の区切り。 -/
abbrev RepositoryReporter.Key := Performance.Group × Nat

/-- 仕事の一片のセルの鍵。 -/
def RepositoryReporter.key (l : Activity.Log) (cal : Performance.Calendar) (w : Activity.Work) : RepositoryReporter.Key :=
  (Performance.group cal w, RepositoryReporter.era l w)

/-- 鍵 `k` のセルに入る仕事の一片。 -/
def RepositoryReporter.inCell (l : Activity.Log) (cal : Performance.Calendar) (k : RepositoryReporter.Key) :
    List Activity.Work :=
  l.works.filter fun w => decide (RepositoryReporter.key l cal w = k)

/-- ID が指す Issue の番号。 -/
def RepositoryReporter.issueOf : Activity.Ref → Option Nat
  | .issue n => some n
  | _ => none

/-- 仕事の一片の重さ。向き合った Issue の重さ `weight` を足したもの。Issue に向き合わない仕事は 0 である。 -/
def RepositoryReporter.workWeight (weight : Nat → Nat) (w : Activity.Work) : Nat :=
  ((w.subjects.filterMap RepositoryReporter.issueOf).map weight).sum

/-- 差し戻された審査の出来事。どの PR かは問わない。 -/
def RepositoryReporter.returned : Activity.Event.Kind → Bool
  | .reviewed _ .returned => true
  | _ => false

/-- 表のセル。 -/
structure RepositoryReporter.Cell where
  group : Performance.Group -- 役割 × モデル × 時間帯
  era : Nat                 -- 任免の区切り
  trials : Nat              -- 試行の数（仕事の一片の数）
  weight : Nat              -- 重さ（仕事の一片の重さの和）
  times : Performance.Times -- 三つの時間
  returns : Nat             -- 差し戻しの回数

/-- 鍵 `k` のセル。 -/
def RepositoryReporter.cell (l : Activity.Log) (cal : Performance.Calendar) (weight : Nat → Nat)
    (human : Activity.Model → Bool) (now : Activity.Time) (k : RepositoryReporter.Key) : RepositoryReporter.Cell :=
  let ws := RepositoryReporter.inCell l cal k
  ⟨k.1, k.2, ws.length, (ws.map (RepositoryReporter.workWeight weight)).sum, Performance.times human now ws,
    (ws.flatMap (·.events)).countP (RepositoryReporter.returned ·.kind)⟩

/-- そのまま比べられる。二つのセルの重さが同じ。重さが違えば、三つの時間の差は仕事の重さの差でもありうる。 -/
def RepositoryReporter.Cell.Comparable (x y : RepositoryReporter.Cell) : Prop :=
  x.weight = y.weight

instance (x y : RepositoryReporter.Cell) : Decidable (x.Comparable y) :=
  inferInstanceAs (Decidable (_ = _))

/-- 重さが、分割の費用から読める。番号 `n` の Issue は、番号の引き先 `ids` が引く Issue で、重さは、その Issue が表す計画の子の費用
（`Task.Plan.childCost`）を、割る時点の断面 `split n` で見込んだものである。引けない番号の重さは 0 である。
どの計画を当てるかは、作業の記録とリポジトリの記録を結ぶ番号の引き先（`RepositoryReporter.Grounded`）で決まる。
割る時点の断面は、どちらの記録も持たないので、前提として与える。重さは見込みで、測ったものではない。 -/
def RepositoryReporter.Weighed (weight : Nat → Nat) (ids : Activity.Ids) (split : Nat → Artifact) (c : Developer)
    (automated : List Evidence) (upper : DomainModeling.Context) : Prop :=
  ∀ n, weight n = ((ids.issue n).map fun i => i.taskPlan.childCost c automated upper (split n)).getD 0

/-- 親 Issue の子の番号の重さを足しても、親の計画の割り方の費用（`Task.Plan.splitCost`）を超えない。
子をどれも同じ断面で割ったなら、重さは、割り方の費用を子に分けたものである。 -/
theorem RepositoryReporter.Weighed.sum_le {weight : Nat → Nat} {ids : Activity.Ids} {split : Nat → Artifact}
    {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    (h : RepositoryReporter.Weighed weight ids split c automated upper) (i : Issue) (a : Artifact) (ns : List Nat)
    (hns : ns.map ids.issue = i.children.map some) (ha : ∀ n ∈ ns, split n = a) :
    (ns.map weight).sum ≤ i.taskPlan.splitCost c automated upper a := by
  have hw : ns.map weight =
      (ns.map ids.issue).map fun o => (o.map fun j => j.taskPlan.childCost c automated upper a).getD 0 := by
    rw [List.map_map]; exact List.map_congr_left fun n hn => by rw [h n, ha n hn]; rfl
  rw [hw, hns, List.map_map, Issue.children, List.map_map]
  exact Nat.le_add_right _ _

/-- 重さが分割の費用から読めるなら、セルの重さは、セルの仕事の一片が向き合った Issue の子の費用の見込みを足したものである。 -/
theorem RepositoryReporter.Weighed.cell_weight {weight : Nat → Nat} {ids : Activity.Ids} {split : Nat → Artifact}
    {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    (h : RepositoryReporter.Weighed weight ids split c automated upper) (l : Activity.Log) (cal : Performance.Calendar)
    (human : Activity.Model → Bool) (now : Activity.Time) (k : RepositoryReporter.Key) :
    (RepositoryReporter.cell l cal weight human now k).weight =
      ((RepositoryReporter.inCell l cal k).map fun w => ((w.subjects.filterMap RepositoryReporter.issueOf).map fun n =>
        ((ids.issue n).map fun i => i.taskPlan.childCost c automated upper (split n)).getD 0).sum).sum := by
  show ((RepositoryReporter.inCell l cal k).map (RepositoryReporter.workWeight weight)).sum = _
  congr 1; refine List.map_congr_left fun w _ => ?_
  exact congrArg List.sum (List.map_congr_left fun n _ => h n)

/-! ## 記録から導く数字 -/

/-- 報告の数字。どの部分の数字も、記録から導く（`RepositoryReporter.figures`）。 -/
structure RepositoryReporter.Figures where
  table : List RepositoryReporter.Cell                -- セルごとの、試行の数・重さ・三つの時間・差し戻しの回数
  appointments : List Activity.Appointment            -- 任免を変えた時点
  leadTimes : List (Nat × Nat × Nat)                  -- Issue ごとの作業と解決のリードタイム
  waits : Performance.Wait → Nat                       -- 待ちごとの和
  returns : List (Nat × Nat)                           -- PR ごとの差し戻しの回数
  replies : List (Performance.Band × Nat)              -- 問いの時間帯ごとの、返事までの時間

/-- 記録から報告の数字を導く。入力は、作業の記録 `l`、片付いた流れ `fs`、暦 `cal`、Issue の重さ `weight`、どのモデルが人か `human`、
測る時刻 `now` だけである。重さは、分割の費用から読める（`RepositoryReporter.Weighed`）ものを与える。そのとき、当てる計画は番号の引き先で決まり、
セルの重さは子の費用の見込みの和になる（`RepositoryReporter.Weighed.cell_weight`）。割る時点の断面だけは、前提として与える。セルは、記録にある仕事の一片の鍵を重ねずに並べる。
人がいたかの線（返事が何分以内ならいた）は入力にないので、報告者は持たない。 -/
def RepositoryReporter.figures (l : Activity.Log) (fs : List Performance.Flow) (cal : Performance.Calendar)
    (weight : Nat → Nat) (human : Activity.Model → Bool) (now : Activity.Time) : RepositoryReporter.Figures where
  table := (l.works.map (RepositoryReporter.key l cal)).eraseDups.map (RepositoryReporter.cell l cal weight human now)
  appointments := l.appointments
  leadTimes := fs.map fun f => (f.issue, f.workLeadTime, f.resolutionLeadTime)
  waits := Performance.waitTotal fs
  returns := fs.map fun f => (f.pullRequest, Performance.returnCount l f.pullRequest)
  replies := Performance.replyWaitsByBand l cal

/-- どのセルも、試行が一つ以上ある。セルは記録にある仕事の一片の鍵からだけ作るためである。 -/
theorem RepositoryReporter.trials_pos (l : Activity.Log) (fs : List Performance.Flow) (cal : Performance.Calendar)
    (weight : Nat → Nat) (human : Activity.Model → Bool) (now : Activity.Time) :
    ∀ x ∈ (RepositoryReporter.figures l fs cal weight human now).table, 0 < x.trials := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  obtain ⟨w, hw, hwk⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hw, decide_eq_true hwk⟩)

/-- 並びの数え上げで、`p` なら `q` で、`q` だが `p` でない要素があれば、`q` の数は `p` の数より多い。 -/
theorem RepositoryReporter.countP_lt {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x → q x) → ∀ a ∈ l, q a = true → p a = false → l.countP p < l.countP q
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, h, a, ha, hq, hp => by
    have hm := List.countP_mono_left (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    simp only [List.countP_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [hq, hp, Bool.false_eq_true, ite_false, ite_true]; omega
    · have := RepositoryReporter.countP_lt (fun y hy => h y (List.mem_cons_of_mem _ hy)) a ha' hq hp
      cases hpx : p x <;> cases hqx : q x <;> simp_all <;> omega

/-- 同じ役割で、二つの仕事を始めた時刻の間に任免を変えれば、後の仕事の任免の区切りは大きい。 -/
theorem RepositoryReporter.era_lt {l : Activity.Log} {w w' : Activity.Work} (hr : w.role = w'.role)
    {a : Activity.Appointment} (ha : a ∈ l.appointments) (har : a.role = w.role) (h1 : w.start < a.time)
    (h2 : a.time ≤ w'.start) : RepositoryReporter.era l w < RepositoryReporter.era l w' := by
  unfold RepositoryReporter.era
  refine RepositoryReporter.countP_lt (fun x _ hx => ?_) a ha ?_ ?_
  · simp only [decide_eq_true_eq] at hx ⊢; exact ⟨hx.1.trans hr, by unfold Activity.Time at *; omega⟩
  · simp only [decide_eq_true_eq]; exact ⟨har.trans hr, h2⟩
  · simp only [decide_eq_false_iff_not, not_and]; intro _; unfold Activity.Time at *; omega

/-- 同じセルの二つの仕事を始めた時刻の間に、その役割の任免を変えた時点はない。任免を変える前と後は、同じセルで比べない。 -/
theorem RepositoryReporter.inCell_no_appointment {l : Activity.Log} {cal : Performance.Calendar}
    {k : RepositoryReporter.Key} {w w' : Activity.Work} (hw : w ∈ RepositoryReporter.inCell l cal k)
    (hw' : w' ∈ RepositoryReporter.inCell l cal k) {a : Activity.Appointment} (ha : a ∈ l.appointments)
    (har : a.role = w.role) (h1 : w.start < a.time) (h2 : a.time ≤ w'.start) : False := by
  have hk := of_decide_eq_true (List.mem_filter.mp hw).2
  have hk' := of_decide_eq_true (List.mem_filter.mp hw').2
  have he : RepositoryReporter.key l cal w = RepositoryReporter.key l cal w' := hk.trans hk'.symm
  have hr : w.role = w'.role := by
    simpa [RepositoryReporter.key, Performance.group] using congrArg (fun k => k.1.1) he
  have := RepositoryReporter.era_lt hr ha har h1 h2
  have : RepositoryReporter.era l w = RepositoryReporter.era l w' := congrArg Prod.snd he
  omega

/-- 問いから返事までの時間は、問いと返事の時刻の差をそのまま並べる。時間を線で分けず、短い待ちも長い待ちも残す。 -/
theorem RepositoryReporter.replies_raw (l : Activity.Log) (fs : List Performance.Flow) (cal : Performance.Calendar)
    (weight : Nat → Nat) (human : Activity.Model → Bool) (now : Activity.Time) :
    ∀ x ∈ (RepositoryReporter.figures l fs cal weight human now).replies,
      ∃ w ∈ l.works, ∃ q ∈ Performance.replyWaits w.events, x = (cal q.1, q.2 - q.1) := by
  intro x hx
  simp only [RepositoryReporter.figures, Performance.replyWaitsByBand, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨w, hw, q, hq, rfl⟩ := hx
  exact ⟨w, hw, q, hq, rfl⟩

/-- 流れが、記録に結べている。作業の記録 `l` がリポジトリの記録と結べ、どの流れも作業の記録と合い（`Performance.Flow.Agrees`）、
終わりの時刻がリポジトリの状態の移り変わりと合い（`Performance.Flow.Ends`）、開いていた期間が開いている Issue と合う
（`Performance.Tracks`）。記録の決まりではなく、報告の数字が記録から導けるための前提である。 -/
structure RepositoryReporter.Grounded (l : Activity.Log) (states : Activity.Time → Repository) (ids : Activity.Ids)
    (now : Activity.Time) (spans : List Performance.Span) (fs : List Performance.Flow) : Prop where
  linked : l.Linked (states now) ids             -- 作業の記録がリポジトリの記録と結べる
  agrees : ∀ f ∈ fs, f.Agrees l                  -- 流れが作業の記録と合う
  ends : ∀ f ∈ fs, f.Ends states ids             -- 終わりの時刻がリポジトリの状態と合う
  tracks : Performance.Tracks states ids spans   -- 開いていた期間が開いている Issue と合う
  spans : ∀ f ∈ fs, f.span ∈ spans               -- 流れの期間は、開いていた期間に入る

/-- 流れが記録に結べていれば、記録にある仕事の一片が向き合った Issue の番号は、どれも Issue を引き、重さはその Issue の子の費用の見込みである。
向き合った Issue の重さを、計画がないとして 0 にすることはできない。 -/
theorem RepositoryReporter.Grounded.weight {l : Activity.Log} {states : Activity.Time → Repository}
    {ids : Activity.Ids} {now : Activity.Time} {spans : List Performance.Span} {fs : List Performance.Flow}
    (h : RepositoryReporter.Grounded l states ids now spans fs) {weight : Nat → Nat} {split : Nat → Artifact}
    {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    (hw : RepositoryReporter.Weighed weight ids split c automated upper) {w : Activity.Work} (hwl : w ∈ l.works)
    {n : Nat} (hn : Activity.Ref.issue n ∈ w.subjects) :
    ∃ i, ids.issue n = some i ∧ weight n = i.taskPlan.childCost c automated upper (split n) := by
  have hr : (ids.issue n).isSome := h.linked w hwl (.issue n) (List.mem_append_left _ hn)
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hr
  exact ⟨i, hi, by rw [hw n, hi]; rfl⟩

/-- 差し戻しの回数は、流れが持つ差し戻された審査の数と一致する。報告の回数は作業の記録から数え、流れと食い違わない。 -/
theorem RepositoryReporter.Grounded.returns {l : Activity.Log} {states : Activity.Time → Repository}
    {ids : Activity.Ids} {now : Activity.Time} {spans : List Performance.Span} {fs : List Performance.Flow}
    (h : RepositoryReporter.Grounded l states ids now spans fs) (cal : Performance.Calendar) (weight : Nat → Nat)
    (human : Activity.Model → Bool) {f : Performance.Flow} (hf : f ∈ fs) :
    (f.pullRequest, f.rounds.length) ∈ (RepositoryReporter.figures l fs cal weight human now).returns := by
  rw [← (h.agrees f hf).returnCount]
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

/-- 同じ Issue の流れなら、取り込まれた時刻と main に届いた時刻は一つに決まる。リードタイムの終わりは、
報告者が選ぶのではなく、リポジトリの状態から決まる。 -/
theorem RepositoryReporter.ends_unique {states : Activity.Time → Repository} {ids : Activity.Ids}
    {f f' : Performance.Flow} (h : f.Ends states ids) (h' : f'.Ends states ids) (he : f.issue = f'.issue)
    {i : Issue} (hi : ids.issue f.issue = some i) :
    f.merged = f'.merged ∧ f.reachedMain = f'.reachedMain := by
  have hi' : ids.issue f'.issue = some i := he ▸ hi
  refine ⟨Nat.le_antisymm ?_ ?_, Nat.le_antisymm ?_ ?_⟩
  · exact (h.merged _ i hi).mp ((h'.merged _ i hi').mpr (Nat.le_refl _))
  · exact (h'.merged _ i hi').mp ((h.merged _ i hi).mpr (Nat.le_refl _))
  · exact (h.reachedMain _ i hi).mp ((h'.reachedMain _ i hi').mpr (Nat.le_refl _))
  · exact (h'.reachedMain _ i hi').mp ((h.reachedMain _ i hi).mpr (Nat.le_refl _))

/-- 報告のリードタイムの和は、w1 から w6 の待ちの和を足したものに等しい。リードタイムの節と待ちの内訳の節は、
同じ記録から導くので食い違わない。 -/
theorem RepositoryReporter.leadTimes_eq_waits (fs : List Performance.Flow) (h : ∀ f ∈ fs, f.Ordered) :
    (fs.map (·.resolutionLeadTime)).sum =
      Performance.waitTotal fs .unstarted + Performance.waitTotal fs .toPullRequest +
        Performance.waitTotal fs .toApproval + Performance.waitTotal fs .toMerge +
        Performance.waitTotal fs .toParentPullRequest + Performance.waitTotal fs .toMain := by
  induction fs with
  | nil => simp [Performance.waitTotal]
  | cons f fs ih =>
    have := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [Performance.waitTotal, List.map_cons, List.sum_cons] at this ⊢
    rw [Performance.Flow.resolutionLeadTime_eq_sum (h f (List.mem_cons_self ..))]
    omega

/-! ## 書き手 -/

/-- `RepositoryReporter.States fig x q` は「事柄 `q` が、数字 `fig` の部分 `x` を述べる」。どう書くかとは独立に決まる。 -/
opaque RepositoryReporter.States : RepositoryReporter.Figures → RepositoryReporter.Part → Point → Prop

/-- 内容が報告の数字を表す。部分ごとに、その部分が答える問いのそれぞれに、部分を述べる事柄があり、どの事柄も、
どれかの部分を述べる。数字にない事柄（解釈）を内容に足せないようにする。 -/
structure RepositoryReporter.Describes (fig : RepositoryReporter.Figures) (content : Content) : Prop where
  complete : ∀ x ∈ RepositoryReporter.parts, ∀ t ∈ x.answers, ∃ q ∈ content.points,
    RepositoryReporter.States fig x q ∧ q.topic = t                  -- 部分と問いごとに、述べる事柄がある
  sound : ∀ q ∈ content.points, ∃ x ∈ RepositoryReporter.parts,
    RepositoryReporter.States fig x q ∧ q.topic ∈ x.answers          -- どの事柄も、どれかの部分を述べる

/-- 報告者。報告の文書の種類に従い、伝えたいことだけを決める。 -/
def RepositoryReporter.writer (content : Content) : Writer :=
  ⟨content, RepositoryReporter.genre⟩

/-- 報告の数字を表す内容を理解したモデルは、オーナーの目的を果たせる。どの問いにも答える部分があり、
内容がその部分を述べる事柄を持つためである。 -/
theorem RepositoryReporter.Describes.fulfilled {fig : RepositoryReporter.Figures} {content : Content}
    (h : RepositoryReporter.Describes fig content) {K : MentalModel}
    (hu : K.Understands (RepositoryReporter.writer content)) : RepositoryReporter.owner.Fulfilled K := by
  intro g hg t ht
  simp only [RepositoryReporter.owner, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  obtain ⟨x, hx, htx⟩ := RepositoryReporter.answered t ht
  obtain ⟨q, hq, _, htop⟩ := h.complete x hx t htx
  exact ⟨q, hu q hq, htop⟩

/-! ## 検算 -/

/-- 検算。報告の文書は、部分の並びの順に六つの節を持てば、並びに従う。 -/
example (ss : List Section)
    (h : ss.map (·.heading) = ["役割 × モデル × 時間帯", "任免を変えた時点", "リードタイム", "待ちの内訳", "差し戻しの回数", "問いから返事までの時間"]) :
    (RepositoryReporter.document ss).Ordered := by
  simp only [Document.Ordered, RepositoryReporter.document, RepositoryReporter.genre, RepositoryReporter.parts,
    List.map, RepositoryReporter.Part.move, RepositoryReporter.Part.name, h]; decide

/-- 検算。差し戻しの回数の節は省けない。 -/
example (ss : List Section)
    (h : ss.map (·.heading) = ["役割 × モデル × 時間帯", "任免を変えた時点", "リードタイム", "待ちの内訳", "問いから返事までの時間"]) :
    ¬(RepositoryReporter.document ss).Ordered := by
  simp only [Document.Ordered, RepositoryReporter.document, RepositoryReporter.genre, RepositoryReporter.parts,
    List.map, RepositoryReporter.Part.move, RepositoryReporter.Part.name, h]; decide

/-- 検算。同じ役割とモデルでも、任免を 20 で変えれば、10 に始めた仕事と 30 に始めた仕事は別のセルに入り、どちらも試行は一つである。 -/
example : let m : Activity.Model := ⟨"anthropic", "claude-opus"⟩
    let l : Activity.Log := ⟨[⟨.developer, m, 10, some 15, .passed, [.issue 1], []⟩,
      ⟨.developer, m, 30, some 35, .passed, [.issue 2], []⟩], [⟨20, .developer, some ⟨"anthropic", "claude-sonnet"⟩, m⟩]⟩
    ((RepositoryReporter.figures l [] (fun _ => (.weekday, .daytime)) (fun _ => 1) (fun _ => false) 40).table.map
      (·.trials)) = [1, 1] := by
  decide

/-- 検算。三つの時間が同じでも、重さが違うセルはそのまま比べられない。 -/
example : let x : RepositoryReporter.Cell := ⟨(.developer, ⟨"anthropic", "claude-opus"⟩, (.weekday, .daytime)), 0, 2, 3, ⟨10, 10, 0⟩, 0⟩
    ¬x.Comparable { x with weight := 5 } := by
  decide

end Knowledge.Development
