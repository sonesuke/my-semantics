import Knowledge.Development.DeployApprover.Model
import Knowledge.Promotion.Channel.Model
import Knowledge.Promotion.Claim.Model

/-! # デプロイごとのリリースノート -/

namespace Knowledge.Promotion

open Development

/-- 主張の型で作った主張。試行と結果ごとに型が違うので、組にして並べる。 -/
structure Backed (s : Repository) where
  factors : List Factor -- 試行の因子
  trial : Persona.Trial factors -- 試行
  outcome : Validation.Outcome trial -- 結果
  claim : Claim s trial outcome -- 主張

/-- リリースノート。直前のデプロイ一つについて、一つの輪の利用者に届ける。
狭い輪には先に出ていることがあり、輪ごとに加わるもの・出なくなるものが違うので、輪を一つに決める。 -/
structure ReleaseNote (s : Repository) (w : Nat) where
  pre : List Repository.Deployment -- それまでに出したデプロイ
  deployment : Repository.Deployment -- そのデプロイ
  last : s.deployed = pre ++ [deployment] -- 直前に出した
  ring : Nat -- 届ける輪
  inRange : ring ≤ deployment.scope -- そのデプロイが出る輪
  channel : Channel w -- 届けるチャネル
  reach : Nat -- チャネルで知らせる範囲
  within : ∀ r, channel.Reaches reach r → r.ring.map Fin.val = some ring -- その輪の利用者だけに届く
  covers : ∀ r, r.ring.map Fin.val = some ring → channel.Reaches reach r -- その輪の利用者のだれにも届く
  claims : List (Backed s) -- 知らせる主張

namespace ReleaseNote

variable {s : Repository} {w : Nat} (n : ReleaseNote s w)

/-- 届ける輪で見たデプロイ。範囲だけを届ける輪に置き換え、デプロイの承認者が読む差分の定義をそのまま使う。 -/
def atRing : Repository.Deployment := { n.deployment with scope := n.ring }

/-- 届ける輪で加わる、外から見える振る舞い。 -/
noncomputable def added : List Behavior := Repository.Deployment.added n.pre n.atRing

/-- 届ける輪で出なくなる、外から見える振る舞い。 -/
noncomputable def removed : List Behavior := Repository.Deployment.removed n.pre n.atRing

/-- 直前のデプロイの範囲の中の輪には、その断面が出ている。 -/
theorem liveAt_iff {b : Behavior} : s.LiveAt n.ring b ↔ b ∈ n.deployment.artifact.spec.behaviors := by
  simp [Repository.LiveAt, Repository.Deployment.LiveAt, n.last, n.inRange]

/-- 加わると知らせたものは、読む人の輪に今出ていて、デプロイの前には出ていなかった。 -/
theorem added_iff {b : Behavior} :
    b ∈ n.added ↔ b.Exposed ∧ ¬Repository.Deployment.LiveAt n.pre n.ring b ∧ s.LiveAt n.ring b := by
  rw [added, Repository.Deployment.mem_added_iff, n.liveAt_iff]
  exact ⟨fun ⟨m, e, l⟩ => ⟨e, l, m⟩, fun ⟨e, l, m⟩ => ⟨m, e, l⟩⟩

/-- 出なくなると知らせたものは、読む人の輪にデプロイの前は出ていて、今は出ていない。 -/
theorem removed_iff {b : Behavior} :
    b ∈ n.removed ↔ b.Exposed ∧ Repository.Deployment.LiveAt n.pre n.ring b ∧ ¬s.LiveAt n.ring b := by
  rw [removed, Repository.Deployment.mem_removed_iff, n.liveAt_iff]
  exact ⟨fun ⟨l, e, m⟩ => ⟨e, l, m⟩, fun ⟨e, l, m⟩ => ⟨l, e, m⟩⟩

/-- 届く人はみな、届ける輪の利用者で、使う前の人には届かない。 -/
theorem reader_using {r : Recipient w} (h : n.channel.Reaches n.reach r) :
    r.destination = n.ring ∧ Stage.usingProduct.rank ≤ r.stage.rank := by
  have hr := n.within r h
  cases hi : r.ring with
  | none => simp [hi] at hr
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at hr
    refine ⟨by simp [Recipient.destination, hi, hr], Nat.le_of_not_lt fun lt => ?_⟩
    cases hi.symm.trans (r.beforeUse.mpr lt)

/-- 主張で照らし合わせた各操作に対応する振る舞いは、読む人の輪にも出ている。主張の型は直前のデプロイに出ていることを求め、
届ける輪はそのデプロイの範囲の中にあるため。 -/
theorem claim_liveAt (c : Backed s) : ∀ a ∈ Claim.actions c.outcome, ∃ b : Behavior, s.LiveAt n.ring b ∧
    b.factors = c.factors ∧ b.name = a.name ∧ b.params = a.params := by
  intro a ha
  obtain ⟨b, ⟨d, hd, hm⟩, hf, hn, hp⟩ := c.claim.live a ha
  rw [n.last, List.getLast?_concat] at hd
  cases hd
  exact ⟨b, n.liveAt_iff.mpr hm, hf, hn, hp⟩

/-- 検算。狭い輪で先に出していた振る舞いは、その輪の利用者には加わるものにならない。 -/
example {b : Behavior} (before : Repository.Deployment.LiveAt n.pre n.ring b) : b ∉ n.added :=
  fun h => (n.added_iff.mp h).2.1 before

end ReleaseNote
end Knowledge.Promotion
