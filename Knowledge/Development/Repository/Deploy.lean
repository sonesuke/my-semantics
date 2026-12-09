import Knowledge.Development.Repository.Model

/-! # デプロイのモデル

デプロイは、幹の断面を外に出す出来事である。取り込み（PR の承認と実行）とは別の出来事で、取り込んでも外には出ず、
外に出してもリポジトリの中身（ブランチ・Issue・PR・承認）は変わらない。

取り込みは、戻せる。取り込んだ変更は、PR で戻せる。外に出した振る舞いは、戻せない。外に出していた間に、利用者の操作やデータが
その振る舞いの上に残るためである。あとの断面で振る舞いを戻して出し直しても、外に出していた間の巻き込みは残る。
このモデルは利用者も、利用者の操作やデータも持たない。戻せないことは、外に出したことがある（`Repository.Exposed`）が、
デプロイでも取り込みでも減らないこととして表す。外に出したことの記録を消す操作は、どこにもない。 -/

namespace Knowledge.Development

/-- 幹の時点 `n` の断面を外に出したリポジトリ。デプロイの記録を一つ積む。ほかは何も変えない。
幹の今の断面を出すなら `n` は幹の履歴の長さで、前の時点を出し直すこともできる。 -/
def Repository.deploy (s : Repository) (n : Nat) : Repository :=
  { s with deployments := s.deployments ++ [⟨n, s.main.artifactAt n⟩] }

/-! ## 取り込みとの関係

デプロイは、リポジトリの中身を変えない。取り込みは、デプロイの記録を変えない（`Repository.deployments_execute`）。 -/

/-- デプロイしても、幹は変わらない。 -/
@[simp] theorem Repository.main_deploy (s : Repository) (n : Nat) : (s.deploy n).main = s.main := rfl

/-- デプロイしても、幹でないブランチは変わらない。 -/
@[simp] theorem Repository.branches_deploy (s : Repository) (n : Nat) : (s.deploy n).branches = s.branches := rfl

/-- デプロイしても、Issue は変わらない。 -/
@[simp] theorem Repository.issues_deploy (s : Repository) (n : Nat) : (s.deploy n).issues = s.issues := rfl

/-- デプロイしても、PR は変わらない。 -/
@[simp] theorem Repository.pullRequests_deploy (s : Repository) (n : Nat) :
    (s.deploy n).pullRequests = s.pullRequests := rfl

/-- デプロイしても、承認の記録は変わらない。 -/
@[simp] theorem Repository.approvals_deploy (s : Repository) (n : Nat) : (s.deploy n).approvals = s.approvals := rfl

/-- デプロイしても、今の成果物は変わらない。 -/
@[simp] theorem Repository.artifact_deploy (s : Repository) (n : Nat) : (s.deploy n).artifact = s.artifact := rfl

/-- デプロイしても、Issue が解決されたかは変わらない。解決は幹と親のブランチの対応から決まり、デプロイはどちらも変えないため。
外に出すことは、Issue に応えることではない。 -/
theorem Repository.resolved_deploy_iff (s : Repository) (n : Nat) (i : Issue) :
    (s.deploy n).Resolved i ↔ s.Resolved i := by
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
theorem Repository.deployedFromMain_deploy {s : Repository} (h : s.DeployedFromMain) {n : Nat}
    (hn : n ≤ s.main.history.length) : (s.deploy n).DeployedFromMain := by
  intro d hd
  simp only [Repository.deploy, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact h d hd
  · exact ⟨hn, rfl⟩

/-! ## 外に出したこと

外に出している（`Repository.Live`）と、外に出したことがある（`Repository.Exposed`）を分ける。
あとの断面で振る舞いを戻せば、外に出しているものからは消えるが、外に出したことがあるものからは消えない。 -/

/-- 外に出している。最後のデプロイの断面に、振る舞い `b` がある。 -/
def Repository.Live (s : Repository) (b : Behavior) : Prop :=
  ∃ d, s.deployments.getLast? = some d ∧ b ∈ d.artifact.behaviors

/-- 外に出したことがある。どれかのデプロイの断面に、振る舞い `b` がある。
外に出していた間の巻き込み（利用者の操作やデータ）は、このモデルでは持たない。外に出したことがあれば巻き込みがあり得て、
それは戻せないと読む。そのため、この述語が、どの出来事でも減らないことを示す。 -/
def Repository.Exposed (s : Repository) (b : Behavior) : Prop :=
  ∃ d ∈ s.deployments, b ∈ d.artifact.behaviors

/-- 外に出しているものは、外に出したことがある。 -/
theorem Repository.Live.exposed {s : Repository} {b : Behavior} (h : s.Live b) : s.Exposed b := by
  obtain ⟨d, hd, hb⟩ := h
  exact ⟨d, List.mem_of_getLast? hd, hb⟩

/-- デプロイした直後に外に出しているのは、そのデプロイの断面の振る舞いである。 -/
theorem Repository.live_deploy_iff (s : Repository) (n : Nat) (b : Behavior) :
    (s.deploy n).Live b ↔ b ∈ (s.main.artifactAt n).behaviors := by
  simp [Repository.Live, Repository.deploy]

/-- 振る舞いを含む断面をデプロイすれば、その振る舞いは外に出たことになる。 -/
theorem Repository.exposed_deploy_of_mem (s : Repository) {n : Nat} {b : Behavior}
    (h : b ∈ (s.main.artifactAt n).behaviors) : (s.deploy n).Exposed b :=
  ((s.live_deploy_iff n b).mpr h).exposed

/-- 外に出したことは、あとのデプロイで消えない。どの断面を出し直しても、外に出したことがあるまま。 -/
theorem Repository.Exposed.deploy {s : Repository} {b : Behavior} (h : s.Exposed b) (n : Nat) :
    (s.deploy n).Exposed b := by
  obtain ⟨d, hd, hb⟩ := h
  exact ⟨d, by simp [Repository.deploy, hd], hb⟩

/-- 取り込み・破棄は、外に出したことを変えない。PR で変更を戻しても、外に出したことは消えない。
取り込んでも、デプロイしなければ、何も外に出ない。 -/
theorem Repository.exposed_execute_iff (s : Repository) (a : AnyPullRequest.Approved) (b : Behavior) :
    (s.execute a).Exposed b ↔ s.Exposed b := by
  simp [Repository.Exposed]

/-- 外に出した振る舞いは戻せない。外に出した振る舞い `b` を、あとの断面で戻して（`b` のない断面を）出し直すと、
`b` は外に出ているものからは消えるが、外に出したことがあるものには残る。外に出していた間の巻き込みは残る。 -/
theorem Repository.exposed_rollback {s : Repository} {b : Behavior} (h : s.Exposed b) {n : Nat}
    (hn : b ∉ (s.main.artifactAt n).behaviors) : ¬(s.deploy n).Live b ∧ (s.deploy n).Exposed b :=
  ⟨fun hl => hn ((s.live_deploy_iff n b).mp hl), h.deploy n⟩

end Knowledge.Development
