import Knowledge.Development.Repository.Performance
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
  | table     -- 役割 × モデル × 時間帯の表
  | leadTimes -- 二つのリードタイム
  | waits     -- 七つの待ちの内訳
  | returns   -- 差し戻しの回数
  | replies   -- 問いから返事までの時間
  deriving DecidableEq

/-- 報告の部分の並び。並びの順がそのまま節の順になる。 -/
def RepositoryReporter.parts : List RepositoryReporter.Part :=
  [.table, .leadTimes, .waits, .returns, .replies]

/-- 部分が答える問い。速さだけで選ばないよう、モデルと役割の問いには差し戻しの回数も答える。
ボトルネックは、リードタイムに占める待ちの割合で決まるので、リードタイムと待ちの内訳が答える。 -/
def RepositoryReporter.Part.answers : RepositoryReporter.Part → List Topic
  | .table => [RepositoryReporter.Question.model, RepositoryReporter.Question.role, RepositoryReporter.Question.band]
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

/-! ## 記録から導く数字 -/

/-- 報告の数字。どの部分の数字も、記録から導く（`RepositoryReporter.figures`）。 -/
structure RepositoryReporter.Figures where
  table : List (Performance.Group × Performance.Times) -- くくりごとの三つの時間
  leadTimes : List (Nat × Nat × Nat)                  -- Issue ごとの作業と解決のリードタイム
  waits : Performance.Wait → Nat                       -- 待ちごとの和
  returns : List (Nat × Nat)                           -- PR ごとの差し戻しの回数
  replies : List (Performance.Band × Nat)              -- 問いの時間帯ごとの、返事までの時間

/-- 記録から報告の数字を導く。入力は、作業の記録 `l`、片付いた流れ `fs`、暦 `cal`、どのモデルが人か `human`、測る時刻 `now` だけで、
報告者の判断は入らない。くくりは、記録にある仕事の一片のくくりを重ねずに並べる。 -/
def RepositoryReporter.figures (l : Activity.Log) (fs : List Performance.Flow) (cal : Performance.Calendar)
    (human : Activity.Model → Bool) (now : Activity.Time) : RepositoryReporter.Figures where
  table := (l.works.map (Performance.group cal)).eraseDups.map fun g =>
    (g, Performance.times human now (Performance.inGroup l cal g))
  leadTimes := fs.map fun f => (f.issue, f.workLeadTime, f.resolutionLeadTime)
  waits := Performance.waitTotal fs
  returns := fs.map fun f => (f.pullRequest, Performance.returnCount l f.pullRequest)
  replies := Performance.replyWaitsByBand l cal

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

/-- 差し戻しの回数は、流れが持つ差し戻された審査の数と一致する。報告の回数は作業の記録から数え、流れと食い違わない。 -/
theorem RepositoryReporter.Grounded.returns {l : Activity.Log} {states : Activity.Time → Repository}
    {ids : Activity.Ids} {now : Activity.Time} {spans : List Performance.Span} {fs : List Performance.Flow}
    (h : RepositoryReporter.Grounded l states ids now spans fs) (cal : Performance.Calendar)
    (human : Activity.Model → Bool) {f : Performance.Flow} (hf : f ∈ fs) :
    (f.pullRequest, f.rounds.length) ∈ (RepositoryReporter.figures l fs cal human now).returns := by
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

/-- 検算。報告の文書は、部分の並びの順に五つの節を持てば、並びに従う。 -/
example (ss : List Section)
    (h : ss.map (·.heading) = ["役割 × モデル × 時間帯", "リードタイム", "待ちの内訳", "差し戻しの回数", "問いから返事までの時間"]) :
    (RepositoryReporter.document ss).Ordered := by
  simp only [Document.Ordered, RepositoryReporter.document, RepositoryReporter.genre, RepositoryReporter.parts,
    List.map, RepositoryReporter.Part.move, RepositoryReporter.Part.name, h]; decide

/-- 検算。差し戻しの回数の節は省けない。 -/
example (ss : List Section)
    (h : ss.map (·.heading) = ["役割 × モデル × 時間帯", "リードタイム", "待ちの内訳", "問いから返事までの時間"]) :
    ¬(RepositoryReporter.document ss).Ordered := by
  simp only [Document.Ordered, RepositoryReporter.document, RepositoryReporter.genre, RepositoryReporter.parts,
    List.map, RepositoryReporter.Part.move, RepositoryReporter.Part.name, h]; decide

end Knowledge.Development
