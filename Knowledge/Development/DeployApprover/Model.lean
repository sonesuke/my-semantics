import Knowledge.Development.Repository.Deploy
import Knowledge.Documentation.Model
import Knowledge.Development.QualityAssurance.Requirement

/-! # デプロイの承認者

デプロイを、外に出す前に止める役割。取り込みを事前に止めるのが PR の承認者であるように、戻せないデプロイを事前に止めるのも承認者である。
外に出したものは戻らない（`Repository.exposed_rollback`）ので、プロジェクトマネージャーが事後に見つけて手当てを求めても、外に出たものは戻らない。
そのため、デプロイの承認は見張る決まりにせず、型の段で持つ（`Repository.Deployment.Approval`）。承認がなければ、デプロイできない。

承認者が読むのは、どの断面を、どの範囲に出すか、その範囲で外から見える振る舞いの有無がどう変わるか、そして出す断面に対する品質保証の実施である。
加えることだけでなく、除くことも、利用者から見えていたものを取り上げるので、外の巻き込みになる。変えることは、古い振る舞いが出なくなり、
新しい振る舞いが出ることとして、両方に現れる。範囲を絞って出す決まり（`Repository.Deployment.Staged`）と同じく、
その範囲に今出ているものと、出す断面との、有無の違いで読む。

品質保証については、実施した断面が出す断面と同じか、前の断面の結果を使った項目とその理由、
そして前の断面の結果を使った項目が覆う振る舞いのうちそのデプロイで加わる・出なくなる外から見える振る舞いに入るものを読む。
狭い範囲で出した結果の良し悪しと同じく、前の断面の結果を使ってよいかは、承認者が、出す範囲も含めて取り返しのつかなさで判断する。
モデルは、前の断面の結果を使ってよいかの基準を持たない。

観測できない要件とその理由も読む。観測できない要件は、品質保証で確かめられないまま理由を添えて残る（`Artifact.UnobservableJustified`）。
本当に観測できないか、観測以外の根拠が十分かは、承認者が出す断面を判断するときに認める。モデルは、観測できるかの基準を持たない。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 範囲で変わる振る舞い -/

/-- 輪 `k` に今出ている振る舞いの並び。デプロイの並び `pre`（古い順）で、範囲が `k` 以上の最も新しいデプロイの断面の振る舞い。
そういうデプロイがなければ、何も出ていない。 -/
def Repository.Deployment.liveBehaviors (pre : List Repository.Deployment) (k : Nat) : List Behavior :=
  match pre.reverse.find? (fun d => decide (k ≤ d.scope)) with
  | some d => d.artifact.spec.behaviors
  | none => []

/-- 輪 `k` に今出ている振る舞いの並びにあることは、輪 `k` に今出ていることである。 -/
theorem Repository.Deployment.mem_liveBehaviors_iff (pre : List Repository.Deployment) (k : Nat) (b : Behavior) :
    b ∈ Repository.Deployment.liveBehaviors pre k ↔ Repository.Deployment.LiveAt pre k b := by
  unfold Repository.Deployment.liveBehaviors Repository.Deployment.LiveAt
  cases h : pre.reverse.find? (fun d => decide (k ≤ d.scope)) <;> simp

open Classical in
/-- その範囲で加わる、外から見える振る舞い。デプロイの並び `pre` のあとにデプロイ `d` を出すとき、`d` の断面にあり、
`d` の範囲に今出ていない、外から見える振る舞い。 -/
noncomputable def Repository.Deployment.added (pre : List Repository.Deployment) (d : Repository.Deployment) :
    List Behavior :=
  d.artifact.spec.behaviors.filter fun b => decide (b.Exposed ∧ ¬Repository.Deployment.LiveAt pre d.scope b)

open Classical in
/-- その範囲で出なくなる、外から見える振る舞い。デプロイの並び `pre` のあとにデプロイ `d` を出すとき、`d` の範囲に今出ていて、
`d` の断面にない、外から見える振る舞い。 -/
noncomputable def Repository.Deployment.removed (pre : List Repository.Deployment) (d : Repository.Deployment) :
    List Behavior :=
  (Repository.Deployment.liveBehaviors pre d.scope).filter fun b => decide (b.Exposed ∧ b ∉ d.artifact.spec.behaviors)

/-- その範囲で加わる振る舞いは、断面にあり、外から見え、その範囲に今出ていない振る舞いである。 -/
theorem Repository.Deployment.mem_added_iff (pre : List Repository.Deployment) (d : Repository.Deployment) (b : Behavior) :
    b ∈ Repository.Deployment.added pre d ↔
      b ∈ d.artifact.spec.behaviors ∧ b.Exposed ∧ ¬Repository.Deployment.LiveAt pre d.scope b := by
  simp [Repository.Deployment.added]

/-- その範囲で出なくなる振る舞いは、その範囲に今出ていて、外から見え、断面にない振る舞いである。 -/
theorem Repository.Deployment.mem_removed_iff (pre : List Repository.Deployment) (d : Repository.Deployment)
    (b : Behavior) :
    b ∈ Repository.Deployment.removed pre d ↔
      Repository.Deployment.LiveAt pre d.scope b ∧ b.Exposed ∧ b ∉ d.artifact.spec.behaviors := by
  simp [Repository.Deployment.removed, Repository.Deployment.mem_liveBehaviors_iff]

/-- 範囲を絞って出す決まりが問う振る舞いは、どれも、その範囲で加わるか、出なくなる振る舞いにある。
決まりが問うのは、外から見え、その範囲に今出ているものと出す断面とで有無が違う振る舞いで、承認者が読む部分と同じ読みである。 -/
theorem Repository.Deployment.mem_added_or_removed {pre : List Repository.Deployment} {d : Repository.Deployment}
    {b : Behavior} (hb : b.Exposed) (hc : Repository.Deployment.LiveAt pre d.scope b ↔ b ∉ d.artifact.spec.behaviors) :
    b ∈ Repository.Deployment.added pre d ∨ b ∈ Repository.Deployment.removed pre d := by
  rw [Repository.Deployment.mem_added_iff, Repository.Deployment.mem_removed_iff]
  by_cases hl : Repository.Deployment.LiveAt pre d.scope b
  · exact .inr ⟨hl, hb, hc.mp hl⟩
  · exact .inl ⟨Classical.not_not.mp (mt hc.mpr hl), hb, hl⟩

/-! ## 品質保証の読み

出す断面が確かめられたかを読む。実施の記録（`Repository.Run`）から、実施した断面が出す断面と同じかと、
前の断面の結果を使った項目とその理由を取り出し、その項目が覆う振る舞いのうち、このデプロイで加わる・出なくなる外から見える振る舞いを求める。
前の断面の結果を使ってよいかは承認者が出す範囲も含めて取り返しのつかなさで判断し、モデルには基準を置かない。 -/

/-- 品質保証を実施した断面が、出す断面と同じである。幹の時点と断面の両方が一致する。 -/
def Repository.Deployment.SameSection (d : Repository.Deployment) (r : Repository.Run) : Prop :=
  r.point = d.point ∧ r.artifact = d.artifact

/-- 前の断面の結果を使った項目。どの対象のどの項目で、どの幹の時点の結果を、どの理由で使ったかを組で持つ。 -/
structure Repository.Run.Reused where
  target : TestDesign.Target                    -- 検査設計の対象
  item : TestDesign.Item target                 -- 検査項目
  sourcePoint : Nat                             -- 結果を使った元の幹の時点
  reason : Knowledge.Discipline.Justification   -- 前の断面の結果を使った理由

/-- 実施 `r` で、前の断面の結果を使った項目とその理由の並び。断面のスイートのどの設計のどの項目もたどり、
前の断面の結果を使ったものを取り出す。 -/
def Repository.Run.reused (r : Repository.Run) : List Repository.Run.Reused :=
  r.artifact.spec.testDesigns.attach.flatMap fun ⟨td, htd⟩ =>
    td.items.attach.filterMap fun ⟨item, hitem⟩ =>
      match (r.result td.target item (Artifact.suite_of_mem htd hitem)).reuse with
      | some (n, j) => some ⟨td.target, item, n, j⟩
      | none => none

/-- 前の断面の結果を使った項目の並びにあることは、断面のスイートのその項目が、その元の幹の時点と理由で前の断面の結果を使ったことである。 -/
theorem Repository.Run.mem_reused_iff (r : Repository.Run) (x : Repository.Run.Reused) :
    x ∈ r.reused ↔
      ∃ (h : r.artifact.Suite x.target x.item),
        (r.result x.target x.item h).reuse = some (x.sourcePoint, x.reason) := by
  unfold Repository.Run.reused
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨td, htd, item, hitem, hmatch⟩
    cases hr : (r.result td.target item (Artifact.suite_of_mem htd hitem)).reuse with
    | none => simp [hr] at hmatch
    | some p =>
      simp [hr] at hmatch
      subst hmatch
      exact ⟨Artifact.suite_of_mem htd hitem, hr⟩
  · rintro ⟨h, hreuse⟩
    obtain ⟨td, htd, item, hitem, heq⟩ := h
    cases x with
    | mk target item' sourcePoint reason =>
      cases heq
      refine ⟨td, htd, item', hitem, ?_⟩
      dsimp at hreuse
      simp [hreuse]

/-- どの項目も前の断面の結果を使っていなければ、前の断面の結果を使った項目の並びは空である。 -/
theorem Repository.Run.reused_eq_nil_of_none {r : Repository.Run}
    (h : ∀ t item hs, (r.result t item hs).reuse = none) : r.reused = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨hs, hreuse⟩ := (r.mem_reused_iff x).mp hx
  simp [h x.target x.item hs] at hreuse

/-- 検査設計の対象が、振る舞い `b` を覆う。振る舞いの設計ならその振る舞い自身、
ユースケースの設計なら手順にその名前の振る舞いを含む（`UseCase.Behaves`・`Behavior.UsedBy` と同じ対応）。
制約の設計は個別の振る舞いを指さない。 -/
def TestDesign.Target.CoversBehavior : TestDesign.Target → Behavior → Prop
  | .behavior b', b => b' = b
  | .useCase u, b => ∃ s ∈ u.steps, s.name = b.name
  | .constraint _, _ => False

open Classical in
/-- 前の断面の結果を使った項目が覆う振る舞いのうち、デプロイ `d` で加わる・出なくなる外から見える振る舞いに入るもの。 -/
noncomputable def Repository.Deployment.reusedExposed (pre : List Repository.Deployment)
    (d : Repository.Deployment) (r : Repository.Run) : List Behavior :=
  (Repository.Deployment.added pre d ++ Repository.Deployment.removed pre d).filter fun b =>
    decide (∃ x ∈ r.reused, x.target.CoversBehavior b)

/-- 前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いにあることは、
`d` で加わるか出なくなる外から見える振る舞いで、かつ `r` で前の断面の結果を使ったどれかの項目が覆うことである。 -/
theorem Repository.Deployment.mem_reusedExposed_iff (pre : List Repository.Deployment)
    (d : Repository.Deployment) (r : Repository.Run) (b : Behavior) :
    b ∈ Repository.Deployment.reusedExposed pre d r ↔
      (b ∈ Repository.Deployment.added pre d ∨ b ∈ Repository.Deployment.removed pre d) ∧
        ∃ x ∈ r.reused, x.target.CoversBehavior b := by
  simp only [Repository.Deployment.reusedExposed, List.mem_filter, List.mem_append, decide_eq_true_eq]

/-- 前の断面の結果を使った項目がなければ、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いも空である。 -/
theorem Repository.Deployment.reusedExposed_eq_nil_of_no_reuse (pre : List Repository.Deployment)
    (d : Repository.Deployment) {r : Repository.Run} (h : r.reused = []) :
    Repository.Deployment.reusedExposed pre d r = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  obtain ⟨_, x, hx, _⟩ := (Repository.Deployment.mem_reusedExposed_iff pre d r b).mp hb
  simp [h] at hx

open Classical in
/-- デプロイ `d` に際して承認者が読む品質保証の実施。リポジトリの実施の記録のうち、出す断面と同じ断面の最新の実施を引く。 -/
noncomputable def Repository.Deployment.qaRun (s : Repository) (d : Repository.Deployment) :
    Option Repository.Run :=
  s.runs.reverse.find? (fun r => decide (d.SameSection r))

/-- 引いた品質保証の実施は、リポジトリの記録にあり、出す断面と同じ断面である。 -/
theorem Repository.Deployment.qaRun_sameSection {s : Repository} {d : Repository.Deployment} {r : Repository.Run}
    (h : Repository.Deployment.qaRun s d = some r) : r ∈ s.runs ∧ d.SameSection r := by
  unfold Repository.Deployment.qaRun at h
  exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

/-- 出す断面と同じ断面の品質保証を記録すると、その実施が承認者の読む実施になる。 -/
theorem Repository.Deployment.qaRun_record_same {s : Repository} {r : Repository.Run}
    (h : s.Recordable r) {d : Repository.Deployment} (hs : d.SameSection r) :
    Repository.Deployment.qaRun (s.record r h) d = some r := by
  simp [Repository.Deployment.qaRun, Repository.record, hs]

/-- 出す断面と違う断面の品質保証を記録しても、出す断面について引く実施は変わらない。 -/
theorem Repository.Deployment.qaRun_record_ne {s : Repository} {r : Repository.Run}
    (h : s.Recordable r) {d : Repository.Deployment} (hs : ¬d.SameSection r) :
    Repository.Deployment.qaRun (s.record r h) d = Repository.Deployment.qaRun s d := by
  simp [Repository.Deployment.qaRun, Repository.record, hs]

/-- 品質保証を実施した断面が出す断面と同じか。出す断面と同じ断面の実施が記録されていれば真。 -/
noncomputable def Repository.Deployment.qaSameSection (s : Repository) (d : Repository.Deployment) : Bool :=
  (Repository.Deployment.qaRun s d).isSome

open Classical in
/-- 品質保証を実施した断面が出す断面と同じであることは、出す断面と同じ断面の実施が記録にあることである。 -/
theorem Repository.Deployment.qaSameSection_eq_true_iff (s : Repository) (d : Repository.Deployment) :
    Repository.Deployment.qaSameSection s d = true ↔ ∃ r ∈ s.runs, d.SameSection r := by
  unfold Repository.Deployment.qaSameSection Repository.Deployment.qaRun
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, List.mem_reverse.mp (List.mem_of_find?_eq_some hr), by simpa using List.find?_some hr⟩
  · rintro ⟨r, hr, hs⟩
    cases hf : s.runs.reverse.find? (fun r => decide (d.SameSection r)) with
    | some r' => exact ⟨r', rfl⟩
    | none =>
      have := List.find?_eq_none.mp hf r (List.mem_reverse.mpr hr)
      simp [hs] at this

/-- デプロイ `d` に際して承認者が読む、前の断面の結果を使った項目とその理由。
出す断面と同じ断面の最新の実施から取り、実施がなければ空。 -/
noncomputable def Repository.Deployment.qaReused (s : Repository) (d : Repository.Deployment) :
    List Repository.Run.Reused :=
  match Repository.Deployment.qaRun s d with
  | some r => r.reused
  | none => []

/-- デプロイ `d` に際して承認者が読む、前の断面の結果を使った項目が覆う振る舞いのうち、
`d` の範囲で加わる・出なくなる外から見える振る舞いに入るもの。実施がなければ空。 -/
noncomputable def Repository.Deployment.qaReusedExposed (s : Repository) (d : Repository.Deployment) :
    List Behavior :=
  match Repository.Deployment.qaRun s d with
  | some r => Repository.Deployment.reusedExposed s.deployed d r
  | none => []

/-- 出す断面と同じ断面の品質保証を記録すると、その実施の前の断面の結果を使った項目が承認者の読む部分になる。 -/
theorem Repository.Deployment.qaReused_record_same {s : Repository} {r : Repository.Run}
    (h : s.Recordable r) {d : Repository.Deployment} (hs : d.SameSection r) :
    Repository.Deployment.qaReused (s.record r h) d = r.reused := by
  simp [Repository.Deployment.qaReused, Repository.Deployment.qaRun_record_same h hs]

/-- 出す断面と同じ断面の品質保証を記録すると、その実施の前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いが承認者の読む部分になる。 -/
theorem Repository.Deployment.qaReusedExposed_record_same {s : Repository} {r : Repository.Run}
    (h : s.Recordable r) {d : Repository.Deployment} (hs : d.SameSection r) :
    Repository.Deployment.qaReusedExposed (s.record r h) d = Repository.Deployment.reusedExposed s.deployed d r := by
  simp only [Repository.Deployment.qaReusedExposed, Repository.Deployment.qaRun_record_same h hs]
  rfl

/-! ## 観測できない要件の読み -/

open Classical in
/-- 出す断面の、観測できない理由を添えた要件とその理由。断面の要件ごとに、断面にある出どころを対象にする断面の検査設計が添えた理由を並べる。
理由の拾い方は `Artifact.UnobservableJustified` と同じで、断面から消えた出どころの設計が添えた理由は並べない。
観測できるかはモデルが決めないので、理由を添えた要件はどれも並べ、本当に観測できないかは承認者が判断する。 -/
noncomputable def Repository.Deployment.unobservable (d : Repository.Deployment) :
    List (Requirement × Knowledge.Discipline.Justification) :=
  d.artifact.spec.requirements.flatMap fun r =>
    d.artifact.spec.testDesigns.filterMap fun td =>
      if td.TargetsBasis r d.artifact.spec then (td.unobservable r).map (r, ·) else none

/-- 観測できない理由を添えた要件の並びにあることは、出す断面の要件で、断面にある出どころを対象にする断面のどれかの検査設計が
その理由を添えたことである。 -/
theorem Repository.Deployment.mem_unobservable_iff (d : Repository.Deployment) (r : Requirement)
    (j : Knowledge.Discipline.Justification) :
    (r, j) ∈ d.unobservable ↔
      r ∈ d.artifact.spec.requirements ∧ ∃ td ∈ d.artifact.spec.testDesigns,
        td.TargetsBasis r d.artifact.spec ∧ td.unobservable r = some j := by
  simp only [Repository.Deployment.unobservable, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨r', hr', td, htd, h⟩
    split at h
    · next hb =>
      obtain ⟨j', hj', he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨hr', td, htd, hb, hj'⟩
    · cases h
  · rintro ⟨hr, td, htd, hb, hj⟩
    exact ⟨r, hr, td, htd, by simp [hb, hj]⟩

/-- 検算。出どころの制約が断面から消えたら、その制約だけを指す要件の理由は承認者の一覧に残らない。 -/
example (d : Repository.Deployment) (r : Requirement) (j : Knowledge.Discipline.Justification)
    (c : Constraint) (hr : r.basis = [.constraint c]) (hc : c ∉ d.artifact.spec.constraints) :
    (r, j) ∉ d.unobservable := by
  intro h
  obtain ⟨_, _, _, ⟨β, hβ, hw, _⟩, _⟩ := (d.mem_unobservable_iff r j).mp h
  rw [hr, List.mem_singleton] at hβ
  subst β
  exact hc hw

/-! ## 承認者の問い

デプロイの承認者が答えを知りたい問い（話題）。 -/

/-- どの断面を出すのか（`Repository.Deployment.point`） -/
def Repository.Deployment.Approver.Question.point : Topic := ⟨"どの断面を出すのか"⟩

/-- どの範囲に出すのか（`Repository.Deployment.scope`） -/
def Repository.Deployment.Approver.Question.scope : Topic := ⟨"どの範囲に出すのか"⟩

/-- 承認するか（デプロイそのもの） -/
def Repository.Deployment.Approver.Question.approval : Topic := ⟨"外に出してよいか"⟩

/-- その範囲で、外から見える振る舞いの何が加わるのか（`Repository.Deployment.added`） -/
def Repository.Deployment.Approver.Question.added : Topic := ⟨"その範囲で、外から見える振る舞いの何が加わるのか"⟩

/-- その範囲で、外から見える振る舞いの何が出なくなるのか（`Repository.Deployment.removed`） -/
def Repository.Deployment.Approver.Question.removed : Topic := ⟨"その範囲で、外から見える振る舞いの何が出なくなるのか"⟩

/-- 品質保証を実施した断面は、出す断面と同じか（`Repository.Deployment.qaSameSection`） -/
def Repository.Deployment.Approver.Question.qaSameSection : Topic := ⟨"品質保証を実施した断面は、出す断面と同じか"⟩

/-- 前の断面の結果を使った項目と、その理由は何か（`Repository.Deployment.qaReused`） -/
def Repository.Deployment.Approver.Question.reused : Topic := ⟨"前の断面の結果を使った項目と、その理由は何か"⟩

/-- 前の断面の結果を使った項目が覆う振る舞いのうち、その範囲で加わる・出なくなる外から見える振る舞いは何か（`Repository.Deployment.qaReusedExposed`） -/
def Repository.Deployment.Approver.Question.reusedExposed : Topic :=
  ⟨"前の断面の結果を使った項目が覆う振る舞いのうち、その範囲で加わる・出なくなる外から見える振る舞いは何か"⟩

/-- 観測できない要件と、その理由は何か（`Repository.Deployment.unobservable`） -/
def Repository.Deployment.Approver.Question.unobservable : Topic := ⟨"観測できない要件と、その理由は何か"⟩

/-! ## デプロイの部分

承認者が読まなければならない、デプロイの部分。 -/

/-- デプロイの部分。承認者が読まなければならないものの単位。 -/
inductive Repository.Deployment.Approver.Part where
  | point                                      -- 出す断面（幹の時点）
  | scope                                      -- 出す範囲
  | approval                                   -- 承認を求めること
  | added (bs : List Behavior)                 -- その範囲で加わる、外から見える振る舞い
  | removed (bs : List Behavior)               -- その範囲で出なくなる、外から見える振る舞い
  | qaSameSection (same : Bool)                -- 品質保証を実施した断面が出す断面と同じか
  | reused (items : List Repository.Run.Reused)  -- 前の断面の結果を使った項目とその理由
  | reusedExposed (bs : List Behavior)         -- 前の断面の結果を使った項目が覆う、その範囲で加わる・出なくなる外から見える振る舞い
  | unobservable (rs : List (Requirement × Knowledge.Discipline.Justification))  -- 観測できない理由を添えた要件とその理由

/-- 部分の話題。その部分を述べる事柄が答える、承認者の問い。 -/
def Repository.Deployment.Approver.Part.topic : Repository.Deployment.Approver.Part → Topic
  | .point => Repository.Deployment.Approver.Question.point
  | .scope => Repository.Deployment.Approver.Question.scope
  | .approval => Repository.Deployment.Approver.Question.approval
  | .added _ => Repository.Deployment.Approver.Question.added
  | .removed _ => Repository.Deployment.Approver.Question.removed
  | .qaSameSection _ => Repository.Deployment.Approver.Question.qaSameSection
  | .reused _ => Repository.Deployment.Approver.Question.reused
  | .reusedExposed _ => Repository.Deployment.Approver.Question.reusedExposed
  | .unobservable _ => Repository.Deployment.Approver.Question.unobservable

/-- 承認者が読まなければならない部分。リポジトリ `s` に、デプロイ `d` を出すとき。加わる振る舞いも出なくなる振る舞いも、
前の断面の結果を使った項目も、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いも、なくても、ないことを伝える。
振る舞いの有無は、`s` で外に出したデプロイの並びの、`d` の範囲に今出ているものと比べる。
品質保証の実施は、出す断面と同じ断面の最新の記録から読み、前の断面の結果を使ってよいかは、承認者が出す範囲も含めて判断する。
観測できない要件とその理由は出す断面から読み、なくても、ないことを伝える。 -/
noncomputable def Repository.Deployment.Approver.parts (s : Repository) (d : Repository.Deployment) :
    List Repository.Deployment.Approver.Part :=
  [.point, .scope, .approval,
    .added (Repository.Deployment.added s.deployed d),
    .removed (Repository.Deployment.removed s.deployed d),
    .qaSameSection (Repository.Deployment.qaSameSection s d),
    .reused (Repository.Deployment.qaReused s d),
    .reusedExposed (Repository.Deployment.qaReusedExposed s d),
    .unobservable d.unobservable]

/-! ## 承認者 -/

/-- デプロイを外に出してよいかを判断する目的。デプロイの部分の話題に、答えが要る。 -/
noncomputable def Repository.Deployment.Approver.purpose (s : Repository) (d : Repository.Deployment) : Purpose where
  needs t := ∃ x ∈ Repository.Deployment.Approver.parts s d, x.topic = t

/-- デプロイの承認者。デプロイを外に出す前に止める役割で、外に出してよいかを判断する。外の利用者のゲートキーパーで、
戻せない巻き込みを、利用者に代わって判断する。PR の承認者（`PullRequest.approver`）と同じ人でよい。 -/
noncomputable def Repository.Deployment.approver (s : Repository) (d : Repository.Deployment) : Role :=
  ⟨[Repository.Deployment.Approver.purpose s d], by simp⟩

/-! ## 外に出るものは、承認者が読んでいる

外から見える振る舞いの有無を、ある範囲で変えるデプロイは、どれも、その変化を承認者が読む部分に持つ。
承認されたデプロイだけが記録に入るので、範囲で変わる外から見える振る舞いは、どれも、出る前に人が読んで承認している。
品質保証を実施した断面が出す断面と同じかと、前の断面の結果を使った項目とその理由、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いも、出す範囲とともに承認者が読む。 -/

/-- 外から見える振る舞いを、範囲 `k` に加えるデプロイは、その振る舞いを、承認者が読む加わる振る舞いに持つ。 -/
theorem Repository.Deployment.Approver.reads_added {s : Repository} {n k : Nat}
    (a : Repository.Deployment.Approval (s.deployRequest n k)) {b : Behavior} (hb : b.Exposed)
    (hn : ¬s.LiveAt k b) (hl : (s.deploy n k a).LiveAt k b) :
    ∃ bs, .added bs ∈ Repository.Deployment.Approver.parts s (s.deployRequest n k) ∧ b ∈ bs := by
  refine ⟨Repository.Deployment.added s.deployed (s.deployRequest n k),
    by simp [Repository.Deployment.Approver.parts], ?_⟩
  rw [Repository.Deployment.mem_added_iff]
  exact ⟨(s.liveAt_deploy_of_le a (Nat.le_refl k) b).mp hl, hb, hn⟩

/-- 範囲 `k` に出ていた外から見える振る舞いを、出なくするデプロイは、その振る舞いを、承認者が読む出なくなる振る舞いに持つ。
振る舞いを除くことも、利用者から見えていたものを取り上げるので、承認者が出す前に読む。 -/
theorem Repository.Deployment.Approver.reads_removed {s : Repository} {n k : Nat}
    (a : Repository.Deployment.Approval (s.deployRequest n k)) {b : Behavior} (hb : b.Exposed)
    (hl : s.LiveAt k b) (hn : ¬(s.deploy n k a).LiveAt k b) :
    ∃ bs, .removed bs ∈ Repository.Deployment.Approver.parts s (s.deployRequest n k) ∧ b ∈ bs := by
  refine ⟨Repository.Deployment.removed s.deployed (s.deployRequest n k),
    by simp [Repository.Deployment.Approver.parts], ?_⟩
  rw [Repository.Deployment.mem_removed_iff]
  exact ⟨hl, hb, fun hm => hn ((s.liveAt_deploy_of_le a (Nat.le_refl k) b).mpr hm)⟩

/-- 外から見える振る舞いを、ある輪 `k'` に初めて出すデプロイは、その振る舞いを、承認者が読む加わる振る舞いに持つ。
外に初めて出るものは、どれも、出る前に人が読んで承認している。 -/
theorem Repository.Deployment.Approver.reads_of_exposedAt_deploy {s : Repository} {n k k' : Nat}
    (a : Repository.Deployment.Approval (s.deployRequest n k)) {b : Behavior} (hb : b.Exposed)
    (hn : ¬s.ExposedAt k' b) (he : (s.deploy n k a).ExposedAt k' b) :
    ∃ bs, .added bs ∈ Repository.Deployment.Approver.parts s (s.deployRequest n k) ∧ b ∈ bs := by
  obtain ⟨hk, hm⟩ := ((s.exposedAt_deploy_iff n k k' a b).mp he).resolve_left hn
  exact Repository.Deployment.Approver.reads_added a hb (fun hl => hn (hl.exposedAt.mono hk))
    ((s.liveAt_deploy_of_le a (Nat.le_refl k) b).mpr hm)

/-- 出す断面で品質保証を記録していれば、承認者が読む部分に、実施した断面が出す断面と同じであることが入る。 -/
theorem Repository.Deployment.Approver.reads_qaSameSection_of_record {s : Repository} {r : Repository.Run}
    (hr : s.Recordable r) (k : Nat) :
    .qaSameSection true ∈
      Repository.Deployment.Approver.parts (s.record r hr) ((s.record r hr).deployRequest r.point k) := by
  have hs : ((s.record r hr).deployRequest r.point k).SameSection r :=
    ⟨rfl, hr.2.1⟩
  simp [Repository.Deployment.Approver.parts, Repository.Deployment.qaSameSection,
    Repository.Deployment.qaRun_record_same hr hs]

/-- 記録にあるどの品質保証も出す断面と違う断面なら、承認者が読む部分に、実施した断面が出す断面と違うことが入る。
品質保証のあとに修正が幹に届いた場合も、修正後の断面については偽として読まれる。 -/
theorem Repository.Deployment.Approver.reads_qaSameSection_false_of_diff {s : Repository}
    {d : Repository.Deployment} (h : ∀ r ∈ s.runs, ¬d.SameSection r) :
    .qaSameSection false ∈ Repository.Deployment.Approver.parts s d := by
  have hf : Repository.Deployment.qaSameSection s d = false := by
    cases hb : Repository.Deployment.qaSameSection s d with
    | false => rfl
    | true =>
      obtain ⟨r, hr, hs⟩ := (Repository.Deployment.qaSameSection_eq_true_iff s d).mp hb
      exact False.elim (h r hr hs)
  simp [Repository.Deployment.Approver.parts, hf]

/-- 出す断面の品質保証で前の断面の結果を使った項目があれば、その項目と元の幹の時点と理由が、承認者が読む部分に入る。 -/
theorem Repository.Deployment.Approver.reads_reused_of_record {s : Repository} {r : Repository.Run}
    (hr : s.Recordable r) (k : Nat) {t : TestDesign.Target} {item : TestDesign.Item t}
    (hs : r.artifact.Suite t item) {n : Nat} {j : Knowledge.Discipline.Justification}
    (hreuse : (r.result t item hs).reuse = some (n, j)) :
    ∃ items, .reused items ∈
        Repository.Deployment.Approver.parts (s.record r hr) ((s.record r hr).deployRequest r.point k) ∧
      (⟨t, item, n, j⟩ : Repository.Run.Reused) ∈ items := by
  have hsame : ((s.record r hr).deployRequest r.point k).SameSection r :=
    ⟨rfl, hr.2.1⟩
  refine ⟨r.reused, ?_, (r.mem_reused_iff ⟨t, item, n, j⟩).mpr ⟨hs, hreuse⟩⟩
  simp [Repository.Deployment.Approver.parts, Repository.Deployment.qaReused_record_same hr hsame]

/-- 出す断面の品質保証で前の断面の結果を使った項目が、その範囲で加わる外から見える振る舞いを覆うなら、
その振る舞いは、承認者が読む、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いに入る。 -/
theorem Repository.Deployment.Approver.reads_reusedExposed_added {s : Repository} {r : Repository.Run}
    (hr : s.Recordable r) {k : Nat}
    (a : Repository.Deployment.Approval ((s.record r hr).deployRequest r.point k))
    {b : Behavior} (hb : b.Exposed) (hn : ¬s.LiveAt k b)
    (hl : ((s.record r hr).deploy r.point k a).LiveAt k b)
    {t : TestDesign.Target} {item : TestDesign.Item t} (hs : r.artifact.Suite t item)
    {n : Nat} {j : Knowledge.Discipline.Justification}
    (hreuse : (r.result t item hs).reuse = some (n, j))
    (hcov : t.CoversBehavior b) :
    ∃ bs, .reusedExposed bs ∈
        Repository.Deployment.Approver.parts (s.record r hr) ((s.record r hr).deployRequest r.point k) ∧
      b ∈ bs := by
  let s' := s.record r hr
  let d := s'.deployRequest r.point k
  have hsame : d.SameSection r := ⟨rfl, hr.2.1⟩
  refine ⟨Repository.Deployment.reusedExposed s.deployed d r, ?_, ?_⟩
  · simp [Repository.Deployment.Approver.parts, Repository.Deployment.qaReusedExposed_record_same hr hsame, s', d]
  · rw [Repository.Deployment.mem_reusedExposed_iff]
    refine ⟨.inl ?_, ⟨t, item, n, j⟩, (r.mem_reused_iff ⟨t, item, n, j⟩).mpr ⟨hs, hreuse⟩, hcov⟩
    rw [Repository.Deployment.mem_added_iff]
    exact ⟨(s'.liveAt_deploy_of_le a (Nat.le_refl k) b).mp hl, hb, hn⟩

/-- 出す断面の品質保証で前の断面の結果を使った項目が、その範囲で出なくなる外から見える振る舞いを覆うなら、
その振る舞いは、承認者が読む、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いに入る。振る舞いの変更で古い振る舞いが出なくなるときも、手順にその名前を持つユースケースの項目で前の断面の結果を使っていればここに現れる。 -/
theorem Repository.Deployment.Approver.reads_reusedExposed_removed {s : Repository} {r : Repository.Run}
    (hr : s.Recordable r) {k : Nat}
    (a : Repository.Deployment.Approval ((s.record r hr).deployRequest r.point k))
    {b : Behavior} (hb : b.Exposed) (hl : s.LiveAt k b)
    (hn : ¬((s.record r hr).deploy r.point k a).LiveAt k b)
    {t : TestDesign.Target} {item : TestDesign.Item t} (hs : r.artifact.Suite t item)
    {n : Nat} {j : Knowledge.Discipline.Justification}
    (hreuse : (r.result t item hs).reuse = some (n, j))
    (hcov : t.CoversBehavior b) :
    ∃ bs, .reusedExposed bs ∈
        Repository.Deployment.Approver.parts (s.record r hr) ((s.record r hr).deployRequest r.point k) ∧
      b ∈ bs := by
  let s' := s.record r hr
  let d := s'.deployRequest r.point k
  have hsame : d.SameSection r := ⟨rfl, hr.2.1⟩
  refine ⟨Repository.Deployment.reusedExposed s.deployed d r, ?_, ?_⟩
  · simp [Repository.Deployment.Approver.parts, Repository.Deployment.qaReusedExposed_record_same hr hsame, s', d]
  · rw [Repository.Deployment.mem_reusedExposed_iff]
    refine ⟨.inr ?_, ⟨t, item, n, j⟩, (r.mem_reused_iff ⟨t, item, n, j⟩).mpr ⟨hs, hreuse⟩, hcov⟩
    rw [Repository.Deployment.mem_removed_iff]
    exact ⟨hl, hb, fun hm => hn ((s'.liveAt_deploy_of_le a (Nat.le_refl k) b).mpr hm)⟩

/-- 承認者の目的は、出す範囲とあわせて、実施した断面が出す断面と同じか・前の断面の結果を使った項目とその理由・前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いの問いへの答えを求める。 -/
theorem Repository.Deployment.Approver.purpose_needs_qa (s : Repository) (d : Repository.Deployment) :
    (Repository.Deployment.Approver.purpose s d).needs Repository.Deployment.Approver.Question.scope ∧
    (Repository.Deployment.Approver.purpose s d).needs Repository.Deployment.Approver.Question.qaSameSection ∧
    (Repository.Deployment.Approver.purpose s d).needs Repository.Deployment.Approver.Question.reused ∧
    (Repository.Deployment.Approver.purpose s d).needs Repository.Deployment.Approver.Question.reusedExposed := by
  refine ⟨⟨.scope, by simp [Repository.Deployment.Approver.parts], rfl⟩,
    ⟨.qaSameSection (Repository.Deployment.qaSameSection s d), by simp [Repository.Deployment.Approver.parts], rfl⟩,
    ⟨.reused (Repository.Deployment.qaReused s d), by simp [Repository.Deployment.Approver.parts], rfl⟩,
    ⟨.reusedExposed (Repository.Deployment.qaReusedExposed s d), by simp [Repository.Deployment.Approver.parts], rfl⟩⟩

/-- 出す断面にある要件の、同じ断面にある出どころを対象にする検査設計が、その要件に観測できない理由を添えていれば、その要件と理由は、承認者が読む部分に入る。
品質保証で確かめられないまま残る要件は、どれも出る前に承認者が読み、理由を認めるかを判断する。 -/
theorem Repository.Deployment.Approver.reads_unobservable (s : Repository) (d : Repository.Deployment)
    {r : Requirement} (hr : r ∈ d.artifact.spec.requirements) {td : TestDesign} (htd : td ∈ d.artifact.spec.testDesigns)
    (hb : td.TargetsBasis r d.artifact.spec)
    {j : Knowledge.Discipline.Justification} (hj : td.unobservable r = some j) :
    ∃ rs, .unobservable rs ∈ Repository.Deployment.Approver.parts s d ∧ (r, j) ∈ rs :=
  ⟨d.unobservable, by simp [Repository.Deployment.Approver.parts],
    (d.mem_unobservable_iff r j).mpr ⟨hr, td, htd, hb, hj⟩⟩

/-- 出す断面で品質保証が確かめられないまま残る要件は、観測できないとして理由を添えたもので、承認者が読む部分に入る。 -/
theorem Repository.Deployment.Approver.reads_unassured (s : Repository) (d : Repository.Deployment)
    (ho : d.artifact.ObservableAssured) (hu : d.artifact.UnobservableJustified)
    {r : Requirement} (hr : r ∈ d.artifact.spec.requirements) (hn : ¬r.Assured d.artifact) :
    ∃ rs, .unobservable rs ∈ Repository.Deployment.Approver.parts s d ∧ ∃ j, (r, j) ∈ rs := by
  obtain ⟨_, td, htd, hb, j, hj⟩ := Artifact.unassured_unobservable ho hu hr hn
  obtain ⟨rs, hp, hm⟩ := Repository.Deployment.Approver.reads_unobservable s d hr htd hb hj
  exact ⟨rs, hp, j, hm⟩

/-- 検算。品質保証の実施が一度もなければ、実施した断面が出す断面と同じかは偽で、前の断面の結果を使った項目も、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いも空になる。 -/
example {s : Repository} (h : s.runs = []) (d : Repository.Deployment) :
    Repository.Deployment.qaSameSection s d = false ∧
    Repository.Deployment.qaReused s d = [] ∧
    Repository.Deployment.qaReusedExposed s d = [] := by
  simp [Repository.Deployment.qaSameSection, Repository.Deployment.qaReused,
    Repository.Deployment.qaReusedExposed, Repository.Deployment.qaRun, h]

/-- 検算。初回の品質保証の実施には前の断面の結果を使った項目を置けないので、前の断面の結果を使った項目も、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いも空になる。 -/
example {r : Repository.Run} (h : r.Sourced []) (pre : List Repository.Deployment) (d : Repository.Deployment) :
    r.reused = [] ∧ Repository.Deployment.reusedExposed pre d r = [] := by
  have hnone : ∀ t item hs, (r.result t item hs).reuse = none := by
    intro t item hs
    cases he : (r.result t item hs).reuse with
    | none => rfl
    | some pair =>
      obtain ⟨p, hp, _⟩ := (h t item hs pair.1 pair.2 he).2
      exact False.elim (List.not_mem_nil hp)
  have hr := Repository.Run.reused_eq_nil_of_none hnone
  exact ⟨hr, Repository.Deployment.reusedExposed_eq_nil_of_no_reuse pre d hr⟩

/-- 検算。ユースケースの項目で前の断面の結果を使い、その手順がデプロイで出なくなる外から見える振る舞いの名前を含むなら、
その振る舞いは、前の断面の結果を使った項目が覆う加わる・出なくなる外から見える振る舞いに入る。 -/
example {pre : List Repository.Deployment} {d : Repository.Deployment} {r : Repository.Run}
    {u : UseCase} {item : TestDesign.Item (.useCase u)} (hs : r.artifact.Suite (.useCase u) item)
    {n : Nat} {j : Knowledge.Discipline.Justification} (hreuse : (r.result (.useCase u) item hs).reuse = some (n, j))
    {b : Behavior} (hrem : b ∈ Repository.Deployment.removed pre d)
    {st : UseCase.Step} (hst : st ∈ u.steps) (hname : st.name = b.name) :
    b ∈ Repository.Deployment.reusedExposed pre d r := by
  rw [Repository.Deployment.mem_reusedExposed_iff]
  exact ⟨.inr hrem, ⟨.useCase u, item, n, j⟩, (r.mem_reused_iff _).mpr ⟨hs, hreuse⟩, ⟨st, hst, hname⟩⟩

/-- 検算。前の断面の結果を使った項目が加わる外から見える振る舞いを覆っていても、承認があればどの範囲にもデプロイできる。
前の断面の結果を使ってよいかの基準をモデルは持たず、出す範囲も含めて承認者が取り返しのつかなさで判断する。 -/
example {s : Repository} {r : Repository.Run} (hr : s.Recordable r) (k : Nat)
    (a : Repository.Deployment.Approval ((s.record r hr).deployRequest r.point k))
    {b : Behavior} (hb : b.Exposed) (hn : ¬s.LiveAt k b)
    (hl : ((s.record r hr).deploy r.point k a).LiveAt k b)
    {t : TestDesign.Target} {item : TestDesign.Item t} (hs : r.artifact.Suite t item)
    {n : Nat} {j : Knowledge.Discipline.Justification}
    (hreuse : (r.result t item hs).reuse = some (n, j))
    (hcov : t.CoversBehavior b) :
    (∃ bs, .reusedExposed bs ∈
        Repository.Deployment.Approver.parts (s.record r hr) ((s.record r hr).deployRequest r.point k) ∧
      b ∈ bs) ∧
    ((s.record r hr).deploy r.point k a).ExposedAt k b :=
  ⟨Repository.Deployment.Approver.reads_reusedExposed_added hr a hb hn hl hs hreuse hcov,
   hl.exposedAt⟩

end Knowledge.Development
