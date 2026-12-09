import Knowledge.Development.Repository.Model

/-! # デプロイのモデル

デプロイは、幹の断面を外に出す出来事である。取り込み（PR の承認と実行）とは別の出来事で、取り込んでも外には出ず、
外に出してもリポジトリの中身（ブランチ・Issue・PR・承認）は変わらない。

取り込みは、戻せる。取り込んだ変更は、PR で戻せる。外に出した振る舞いは、戻せない。外に出していた間に、利用者の操作やデータが
その振る舞いの上に残るためである。あとの断面で振る舞いを戻して出し直しても、外に出していた間の巻き込みは残る。
このモデルは利用者も、利用者の操作やデータも持たない。戻せないことは、外に出したことがある（`Repository.Exposed`）が、
デプロイでも取り込みでも減らないこととして表す。外に出したことの記録を消す操作は、どこにもない。

巻き込みをなくせないなら、量を絞る。デプロイは外に出す範囲（入れ子の輪）を持ち、外から見える振る舞いの変更は、
狭い輪で出してから広げる（`Repository.Staged`）。間違えても、巻き込むのは狭い輪の利用者だけで、その輪の中で戻して手当てできる
（`Repository.scoped_rollback`）。

それでも、外に出したものは戻らないので、出す前に人が止められるようにする。取り込みが承認された PR だけを入れるように、
デプロイは承認されたものだけを記録に積む（`Repository.Deployment.Approval`）。承認がなければ、デプロイできない。
承認者が何を読んで判断するかは、デプロイの承認者（`Repository.Deployment.approver`）で定める。 -/

namespace Knowledge.Development

/-- 幹の時点 `n` の断面を、範囲 `k` に出すデプロイ。承認を求める対象。 -/
def Repository.deployRequest (s : Repository) (n k : Nat) : Repository.Deployment :=
  ⟨n, s.main.artifactAt n, k⟩

/-- 幹の時点 `n` の断面を、範囲 `k` に外に出したリポジトリ。そのデプロイの承認 `a` を取り、承認されたデプロイの記録を一つ積む。
ほかは何も変えない。承認がなければ、デプロイできない。取り込み（`Repository.execute`）が、承認された PR を取るのと同じ形。
幹の今の断面を出すなら `n` は幹の履歴の長さで、前の時点を出し直すこともできる。 -/
def Repository.deploy (s : Repository) (n k : Nat) (a : Repository.Deployment.Approval (s.deployRequest n k)) :
    Repository :=
  { s with deployments := s.deployments ++ [⟨s.deployRequest n k, a⟩] }

/-- デプロイすれば、外に出したデプロイの並びに、そのデプロイが一つ積まれる。 -/
@[simp] theorem Repository.deployed_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) :
    (s.deploy n k a).deployed = s.deployed ++ [s.deployRequest n k] := by
  simp [Repository.deploy, Repository.deployed]

/-- 承認を実行しても、外に出したデプロイの並びは変わらない。 -/
@[simp] theorem Repository.deployed_execute (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).deployed = s.deployed := by
  simp [Repository.deployed]

/-- 外に出したデプロイは、どれも承認されている。外に出したデプロイの並びのどのデプロイにも、デプロイの記録に承認がある。 -/
theorem Repository.approved_of_mem_deployed {s : Repository} {d : Repository.Deployment} (h : d ∈ s.deployed) :
    ∃ a : Repository.Deployment.Approval d, (⟨d, a⟩ : Repository.Deployment.Approved) ∈ s.deployments := by
  simp only [Repository.deployed, List.mem_map] at h
  obtain ⟨⟨d', a⟩, ha, rfl⟩ := h
  exact ⟨a, ha⟩

/-! ## 取り込みとの関係

デプロイは、リポジトリの中身を変えない。取り込みは、デプロイの記録を変えない（`Repository.deployments_execute`）。 -/

/-- デプロイしても、幹は変わらない。 -/
@[simp] theorem Repository.main_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).main = s.main := rfl

/-- デプロイしても、幹でないブランチは変わらない。 -/
@[simp] theorem Repository.branches_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).branches = s.branches := rfl

/-- デプロイしても、Issue は変わらない。 -/
@[simp] theorem Repository.issues_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).issues = s.issues := rfl

/-- デプロイしても、PR は変わらない。 -/
@[simp] theorem Repository.pullRequests_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) :
    (s.deploy n k a).pullRequests = s.pullRequests := rfl

/-- デプロイしても、承認の記録は変わらない。 -/
@[simp] theorem Repository.approvals_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).approvals = s.approvals := rfl

/-- デプロイしても、今の成果物は変わらない。 -/
@[simp] theorem Repository.artifact_deploy (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).artifact = s.artifact := rfl

/-- デプロイしても、Issue が解決されたかは変わらない。解決は幹と親のブランチの対応から決まり、デプロイはどちらも変えないため。
外に出すことは、Issue に応えることではない。 -/
theorem Repository.resolved_deploy_iff (s : Repository) (n k : Nat) (a : Repository.Deployment.Approval (s.deployRequest n k)) (i : Issue) :
    (s.deploy n k a).Resolved i ↔ s.Resolved i := by
  constructor
  · intro h
    induction h with
    | change h => exact .change h
    | parent hm hi ha => exact .parent hm hi ha
    | unpaired hc hn _ ih => exact .unpaired hc hn ih
  · intro h
    induction h with
    | change h => exact .change h
    | parent hm hi ha => exact .parent hm hi ha
    | unpaired hc hn _ ih => exact .unpaired hc hn ih

/-- 幹の時点を指してデプロイすれば、デプロイは幹から出すという決まりは保たれる。 -/
theorem Repository.deployedFromMain_deploy {s : Repository} (h : s.DeployedFromMain) {n : Nat} (k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (hn : n ≤ s.main.history.length) :
    (s.deploy n k a).DeployedFromMain := by
  intro d hd
  simp only [Repository.deployed_deploy, Repository.main_deploy, List.mem_append, List.mem_singleton] at hd ⊢
  rcases hd with hd | rfl
  · exact h d hd
  · exact ⟨hn, rfl⟩

/-! ## 外に出したこと

外に出している（`Repository.Live`）と、外に出したことがある（`Repository.Exposed`）を分ける。
あとの断面で振る舞いを戻せば、外に出しているものからは消えるが、外に出したことがあるものからは消えない。 -/

/-- 外に出している。最後のデプロイの断面に、振る舞い `b` がある。範囲を持つと、いちばん狭い輪に今出ていることになる
（`Repository.live_iff_liveAt_zero`）。どの範囲のデプロイも、いちばん狭い輪には出るため。 -/
def Repository.Live (s : Repository) (b : Behavior) : Prop :=
  ∃ d, s.deployed.getLast? = some d ∧ b ∈ d.artifact.behaviors

/-- 外に出したことがある。どれかのデプロイの断面に、振る舞い `b` がある。
外に出していた間の巻き込み（利用者の操作やデータ）は、このモデルでは持たない。外に出したことがあれば巻き込みがあり得て、
それは戻せないと読む。そのため、この述語が、どの出来事でも減らないことを示す。 -/
def Repository.Exposed (s : Repository) (b : Behavior) : Prop :=
  ∃ d ∈ s.deployed, b ∈ d.artifact.behaviors

/-- 外に出しているものは、外に出したことがある。 -/
theorem Repository.Live.exposed {s : Repository} {b : Behavior} (h : s.Live b) : s.Exposed b := by
  obtain ⟨d, hd, hb⟩ := h
  exact ⟨d, List.mem_of_getLast? hd, hb⟩

/-- デプロイした直後に外に出しているのは、そのデプロイの断面の振る舞いである。 -/
theorem Repository.live_deploy_iff (s : Repository) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (b : Behavior) :
    (s.deploy n k a).Live b ↔ b ∈ (s.main.artifactAt n).behaviors := by
  simp [Repository.Live, Repository.deployRequest]

/-- 振る舞いを含む断面をデプロイすれば、その振る舞いは外に出たことになる。 -/
theorem Repository.exposed_deploy_of_mem (s : Repository) {n : Nat} (k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) {b : Behavior}
    (h : b ∈ (s.main.artifactAt n).behaviors) : (s.deploy n k a).Exposed b :=
  ((s.live_deploy_iff n k a b).mpr h).exposed

/-- 外に出したことは、あとのデプロイで消えない。どの断面を出し直しても、外に出したことがあるまま。 -/
theorem Repository.Exposed.deploy {s : Repository} {b : Behavior} (h : s.Exposed b) (n k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) : (s.deploy n k a).Exposed b := by
  obtain ⟨d, hd, hb⟩ := h
  exact ⟨d, by simp [hd], hb⟩

/-- 取り込み・破棄は、外に出したことを変えない。PR で変更を戻しても、外に出したことは消えない。
取り込んでも、デプロイしなければ、何も外に出ない。 -/
theorem Repository.exposed_execute_iff (s : Repository) (a : AnyPullRequest.Approved) (b : Behavior) :
    (s.execute a).Exposed b ↔ s.Exposed b := by
  simp [Repository.Exposed]

/-- 外に出した振る舞いは戻せない。外に出した振る舞い `b` を、あとの断面で戻して（`b` のない断面を）出し直すと、
`b` は外に出ているものからは消えるが、外に出したことがあるものには残る。外に出していた間の巻き込みは残る。 -/
theorem Repository.exposed_rollback {s : Repository} {b : Behavior} (h : s.Exposed b) {n : Nat} (k : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (hn : b ∉ (s.main.artifactAt n).behaviors) : ¬(s.deploy n k a).Live b ∧ (s.deploy n k a).Exposed b :=
  ⟨fun hl => hn ((s.live_deploy_iff n k a b).mp hl), h.deploy n k a⟩

/-! ## 外に出す範囲

範囲は入れ子の輪で、範囲 `k` のデプロイは、輪 `0` から輪 `k` までの利用者に断面を出す。輪ごとに、今出ているもの
（`Repository.LiveAt`）と、出したことがあるもの（`Repository.ExposedAt`）を分ける。いちばん狭い輪 `0` では、どちらも
範囲を持たない読み（`Repository.Live`・`Repository.Exposed`）と一致する。 -/

/-- 輪 `k` に今出ている。デプロイの並び `ds`（古い順）で、範囲が `k` 以上の最も新しいデプロイの断面に、振る舞い `b` がある。
並びで定めるのは、デプロイの決まり（`Repository.Deployment.Staged`）を、あるデプロイの前の並びについて問うため。 -/
def Repository.Deployment.LiveAt (ds : List Repository.Deployment) (k : Nat) (b : Behavior) : Prop :=
  ∃ d, ds.reverse.find? (fun d => decide (k ≤ d.scope)) = some d ∧ b ∈ d.artifact.behaviors

/-- 輪 `k` に今出ているなら、範囲が `k` 以上のどれかのデプロイの断面に、その振る舞いがある。 -/
theorem Repository.Deployment.LiveAt.exists_mem {ds : List Repository.Deployment} {k : Nat} {b : Behavior}
    (h : Repository.Deployment.LiveAt ds k b) : ∃ d ∈ ds, k ≤ d.scope ∧ b ∈ d.artifact.behaviors := by
  obtain ⟨d, hd, hb⟩ := h
  have hk := List.find?_some hd
  exact ⟨d, List.mem_reverse.mp (List.mem_of_find?_eq_some hd), by simpa using hk, hb⟩

/-- 輪 `k` に今出ている。 -/
def Repository.LiveAt (s : Repository) (k : Nat) (b : Behavior) : Prop :=
  Repository.Deployment.LiveAt s.deployed k b

/-- 外に出していることは、いちばん狭い輪に今出ていることである。 -/
theorem Repository.live_iff_liveAt_zero (s : Repository) (b : Behavior) : s.Live b ↔ s.LiveAt 0 b := by
  simp only [Repository.Live, Repository.LiveAt, Repository.Deployment.LiveAt, ← List.head?_reverse]
  cases s.deployed.reverse <;> simp [List.find?]

/-- 輪 `k` に出したことがある。範囲が `k` 以上のどれかのデプロイの断面に、振る舞い `b` がある。 -/
def Repository.ExposedAt (s : Repository) (k : Nat) (b : Behavior) : Prop :=
  ∃ d ∈ s.deployed, k ≤ d.scope ∧ b ∈ d.artifact.behaviors

/-- 外に出したことがあるのは、いちばん狭い輪に出したことがあることである。 -/
theorem Repository.exposed_iff_exposedAt_zero (s : Repository) (b : Behavior) : s.Exposed b ↔ s.ExposedAt 0 b := by
  simp [Repository.Exposed, Repository.ExposedAt]

/-- 広い輪に出したことがあれば、それより狭い輪にも出したことがある。 -/
theorem Repository.ExposedAt.mono {s : Repository} {k k' : Nat} {b : Behavior} (h : s.ExposedAt k b) (hk : k' ≤ k) :
    s.ExposedAt k' b := by
  obtain ⟨d, hd, hs, hb⟩ := h
  exact ⟨d, hd, Nat.le_trans hk hs, hb⟩

/-- 輪に今出ているものは、その輪に出したことがある。 -/
theorem Repository.LiveAt.exposedAt {s : Repository} {k : Nat} {b : Behavior} (h : s.LiveAt k b) : s.ExposedAt k b :=
  Repository.Deployment.LiveAt.exists_mem h

/-- 輪に出したことは、あとのデプロイで消えない。 -/
theorem Repository.ExposedAt.deploy {s : Repository} {k : Nat} {b : Behavior} (h : s.ExposedAt k b) (n k' : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k')) : (s.deploy n k' a).ExposedAt k b := by
  obtain ⟨d, hd, hs, hb⟩ := h
  exact ⟨d, by simp [hd], hs, hb⟩

/-- 取り込み・破棄は、輪に出したことを変えない。 -/
theorem Repository.exposedAt_execute_iff (s : Repository) (a : AnyPullRequest.Approved) (k : Nat) (b : Behavior) :
    (s.execute a).ExposedAt k b ↔ s.ExposedAt k b := by
  simp [Repository.ExposedAt]

/-- 範囲 `k` のデプロイは、`k` より広い輪に何も出さない。巻き込む利用者の量は、出す範囲で絞れる。 -/
theorem Repository.exposedAt_deploy_iff (s : Repository) (n k k' : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (b : Behavior) :
    (s.deploy n k a).ExposedAt k' b ↔ s.ExposedAt k' b ∨ (k' ≤ k ∧ b ∈ (s.main.artifactAt n).behaviors) := by
  simp [Repository.ExposedAt, Repository.deployRequest, or_and_right, exists_or]

/-- 範囲 `k` のデプロイの直後、`k` 以下の輪に今出ているのは、そのデプロイの断面の振る舞いである。 -/
theorem Repository.liveAt_deploy_of_le (s : Repository) {n k k' : Nat}
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (hk : k' ≤ k) (b : Behavior) :
    (s.deploy n k a).LiveAt k' b ↔ b ∈ (s.main.artifactAt n).behaviors := by
  simp [Repository.LiveAt, Repository.Deployment.LiveAt, Repository.deployRequest, hk]

/-- 範囲 `k` のデプロイは、`k` より広い輪に今出ているものを変えない。 -/
theorem Repository.liveAt_deploy_of_lt (s : Repository) {n k k' : Nat}
    (a : Repository.Deployment.Approval (s.deployRequest n k)) (hk : k < k') (b : Behavior) :
    (s.deploy n k a).LiveAt k' b ↔ s.LiveAt k' b := by
  simp [Repository.LiveAt, Repository.Deployment.LiveAt, Repository.deployRequest, Nat.not_le.mpr hk]

/-- 狭く出して間違えたら、その範囲の中で戻して手当てできる。振る舞い `b` が輪 `k + 1` 以上に出たことがなければ、
`b` のない断面を範囲 `k` で出し直すと、どの輪にも `b` は出ていない。それでも、外に出したことは残る（`Repository.exposed_rollback`）。
巻き込んだのは、輪 `k` までの利用者だけである。 -/
theorem Repository.scoped_rollback {s : Repository} {b : Behavior} (h : s.Exposed b) {k : Nat}
    (hk : ¬s.ExposedAt (k + 1) b) {n : Nat} (a : Repository.Deployment.Approval (s.deployRequest n k))
    (hn : b ∉ (s.main.artifactAt n).behaviors) :
    (∀ k', ¬(s.deploy n k a).LiveAt k' b) ∧ (s.deploy n k a).Exposed b := by
  refine ⟨fun k' hl => ?_, h.deploy n k a⟩
  rcases Nat.lt_or_ge k k' with hlt | hle
  · exact hk (((s.liveAt_deploy_of_lt a hlt b).mp hl).exposedAt.mono hlt)
  · exact hn ((s.liveAt_deploy_of_le a hle b).mp hl)

/-! ## 範囲を絞って出す決まり

外から見える振る舞いの変更は、狭い輪で出してから広げる。広い輪に出すデプロイが、その輪に今出ているものから、
外から見える振る舞いの有無を変えるなら、その輪の最後のデプロイより後に、より狭い輪で、その振る舞いの有無を同じにして出している。
狭い輪で出したことまでを求め、そこで確かめた結果（問題がなかったか）は持たない。結果を判断するのは人である。 -/

/-- 狭い輪で出してから。デプロイ `d` の前の並び `pre` に、範囲が `d` より狭いデプロイ `d'` があり、`d'` より後のデプロイは
どれも `d` より狭く（`d` の輪に出たデプロイがない）、`d'` と `d` の断面で、振る舞い `b` の有無が同じ。 -/
def Repository.Deployment.TriedNarrower (pre : List Repository.Deployment) (d : Repository.Deployment) (b : Behavior) :
    Prop :=
  ∃ pre' d' mid, pre = pre' ++ d' :: mid ∧ d'.scope < d.scope ∧ (∀ e ∈ mid, e.scope < d.scope) ∧
    (b ∈ d'.artifact.behaviors ↔ b ∈ d.artifact.behaviors)

/-- 範囲を絞って出した。デプロイの並び `ds` で、いちばん狭くないどのデプロイ `d` も、外から見える振る舞いの有無を、
その輪に今出ているものから変えるなら、狭い輪で出してから（`Repository.Deployment.TriedNarrower`）である。
いちばん狭い輪には、いつでも出せる。 -/
def Repository.Deployment.Staged (ds : List Repository.Deployment) : Prop :=
  ∀ pre d post, ds = pre ++ d :: post → 0 < d.scope → ∀ b, b.Exposed →
    (Repository.Deployment.LiveAt pre d.scope b ↔ b ∉ d.artifact.behaviors) →
      Repository.Deployment.TriedNarrower pre d b

/-- 範囲を絞って出した。リポジトリのデプロイの記録が、範囲を絞って出したものである。 -/
def Repository.Staged (s : Repository) : Prop :=
  Repository.Deployment.Staged s.deployed

/-- 決まりに従う並びに、決まりに従うデプロイを一つ積めば、決まりは保たれる。 -/
theorem Repository.Deployment.Staged.snoc {ds : List Repository.Deployment} (h : Repository.Deployment.Staged ds)
    {d : Repository.Deployment}
    (hd : 0 < d.scope → ∀ b, b.Exposed → (Repository.Deployment.LiveAt ds d.scope b ↔ b ∉ d.artifact.behaviors) →
      Repository.Deployment.TriedNarrower ds d b) :
    Repository.Deployment.Staged (ds ++ [d]) := by
  intro pre e post heq
  rcases List.eq_nil_or_concat post with rfl | ⟨post', x, rfl⟩
  · obtain ⟨rfl, he⟩ := List.append_inj' heq rfl
    cases he
    exact hd
  · have heq' : ds ++ [d] = (pre ++ e :: post') ++ [x] := by simpa using heq
    obtain ⟨rfl, -⟩ := List.append_inj' heq' rfl
    exact h pre e post' rfl

/-- 取り込み・破棄は、範囲を絞って出したかを変えない。 -/
theorem Repository.staged_execute_iff (s : Repository) (a : AnyPullRequest.Approved) :
    (s.execute a).Staged ↔ s.Staged := by
  simp [Repository.Staged]

/-- いちばん狭い輪へのデプロイは、いつでも決まりを保つ。 -/
theorem Repository.Staged.deploy_narrowest {s : Repository} (h : s.Staged) (n : Nat)
    (a : Repository.Deployment.Approval (s.deployRequest n 0)) : (s.deploy n 0 a).Staged := by
  unfold Repository.Staged
  rw [Repository.deployed_deploy]
  exact Repository.Deployment.Staged.snoc h fun h0 => absurd h0 (Nat.lt_irrefl 0)

/-- 狭い輪で出してから広げれば、決まりを保つ。最後のデプロイ `d` と同じ時点を、`d` より広い輪へ出し直す。 -/
theorem Repository.Staged.widen {s : Repository} (h : s.Staged) (hw : s.DeployedFromMain)
    {pre : List Repository.Deployment} {d : Repository.Deployment} (hl : s.deployed = pre ++ [d]) {k : Nat}
    (hk : d.scope < k) (a : Repository.Deployment.Approval (s.deployRequest d.point k)) :
    (s.deploy d.point k a).Staged := by
  have hart : d.artifact = s.main.artifactAt d.point := (hw d (by simp [hl])).2
  unfold Repository.Staged
  rw [Repository.deployed_deploy]
  refine Repository.Deployment.Staged.snoc h fun _ b _ _ => ⟨pre, d, [], hl, hk, by simp, ?_⟩
  simp [hart, Repository.deployRequest]

/-- 外から見える振る舞いは、初めて外に出すとき、いちばん狭い輪に出す。範囲を絞って出したなら、外から見える振る舞い `b` を
断面に持つデプロイ `d` の前に、`b` を持つデプロイがなければ、`d` の範囲は `0` である。 -/
theorem Repository.Staged.first_narrowest {s : Repository} (h : s.Staged) {pre post : List Repository.Deployment}
    {d : Repository.Deployment} (heq : s.deployed = pre ++ d :: post) {b : Behavior} (hb : b.Exposed)
    (hm : b ∈ d.artifact.behaviors) (hnew : ∀ e ∈ pre, b ∉ e.artifact.behaviors) : d.scope = 0 := by
  refine Nat.eq_zero_of_not_pos fun hpos => ?_
  have hlive : ¬Repository.Deployment.LiveAt pre d.scope b := fun hl =>
    let ⟨e, he, _, hbe⟩ := hl.exists_mem
    hnew e he hbe
  obtain ⟨pre', d', mid, rfl, -, -, hiff⟩ := h pre d post heq hpos b hb (iff_of_false hlive fun hn => hn hm)
  exact hnew d' (by simp) (hiff.mpr hm)

end Knowledge.Development
