import Knowledge.Development.Repository.Deploy
import Knowledge.Documentation.Model

/-! # デプロイの承認者

デプロイを、外に出す前に止める役割。取り込みを事前に止めるのが PR の承認者であるように、戻せないデプロイを事前に止めるのも承認者である。
外に出したものは戻らない（`Repository.exposed_rollback`）ので、プロジェクトマネージャーが事後に見つけて手当てを求めても、外に出たものは戻らない。
そのため、デプロイの承認は見張る決まりにせず、型の段で持つ（`Repository.Deployment.Approval`）。承認がなければ、デプロイできない。

承認者が読むのは、どの断面を、どの範囲に出すかと、その範囲で、外から見える振る舞いの有無がどう変わるかである。
加えることだけでなく、除くことも、利用者から見えていたものを取り上げるので、外の巻き込みになる。変えることは、古い振る舞いが出なくなり、
新しい振る舞いが出ることとして、両方に現れる。範囲を絞って出す決まり（`Repository.Deployment.Staged`）と同じく、
その範囲に今出ているものと、出す断面との、有無の違いで読む。狭い範囲で出した結果の良し悪しは、承認者が判断し、モデルは持たない。 -/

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

/-! ## デプロイの部分

承認者が読まなければならない、デプロイの部分。 -/

/-- デプロイの部分。承認者が読まなければならないものの単位。 -/
inductive Repository.Deployment.Approver.Part where
  | point                       -- 出す断面（幹の時点）
  | scope                       -- 出す範囲
  | approval                    -- 承認を求めること
  | added (bs : List Behavior)  -- その範囲で加わる、外から見える振る舞い
  | removed (bs : List Behavior)  -- その範囲で出なくなる、外から見える振る舞い

/-- 部分の話題。その部分を述べる事柄が答える、承認者の問い。 -/
def Repository.Deployment.Approver.Part.topic : Repository.Deployment.Approver.Part → Topic
  | .point => Repository.Deployment.Approver.Question.point
  | .scope => Repository.Deployment.Approver.Question.scope
  | .approval => Repository.Deployment.Approver.Question.approval
  | .added _ => Repository.Deployment.Approver.Question.added
  | .removed _ => Repository.Deployment.Approver.Question.removed

/-- 承認者が読まなければならない部分。リポジトリ `s` に、デプロイ `d` を出すとき。加わる振る舞いも出なくなる振る舞いも、
なくても、ないことを伝える。どちらも、`s` で外に出したデプロイの並びの、`d` の範囲に今出ているものと比べる。 -/
noncomputable def Repository.Deployment.Approver.parts (s : Repository) (d : Repository.Deployment) :
    List Repository.Deployment.Approver.Part :=
  [.point, .scope, .approval, .added (Repository.Deployment.added s.deployed d),
    .removed (Repository.Deployment.removed s.deployed d)]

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
承認されたデプロイだけが記録に入るので、範囲で変わる外から見える振る舞いは、どれも、出る前に人が読んで承認している。 -/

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

end Knowledge.Development
