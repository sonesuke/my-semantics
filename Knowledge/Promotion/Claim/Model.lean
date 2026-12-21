import Knowledge.Development.Repository.Deploy
import Knowledge.Promotion.Journey.Cost

/-! # 外に出ている振る舞いと試行から知らせる主張 -/

namespace Knowledge.Promotion

open Development Validation

variable {fs gs : List Factor} {t : Persona.Trial fs} {other : Persona.Trial gs}

/-- 達成と未達のどちらでも、照合するのは記録に残った操作だけ。 -/
def Claim.actions : Outcome t → List Persona.Action
  | .success u => u.actions
  | .failure as .. => as

/-- 誰の何の目的について何を知らせるかを、試行とその結果で固定する。
別の版での達成を流用せず、操作が一つもなければ製品の振る舞いを根拠にできない。
操作名だけでなく、引数と状態の因子も照らし合わせる。 -/
structure Claim (s : Repository) {fs : List Factor} (t : Persona.Trial fs) (o : Outcome t) where
  deployed : ∃ d, s.deployed.getLast? = some d ∧ t.impl = d.artifact.code -- 試した実装
  used : Claim.actions o ≠ [] -- 実際に操作した
  live : ∀ a ∈ Claim.actions o, ∃ b : Behavior, s.Live b ∧ b.factors = fs ∧
    b.name = a.name ∧ b.params = a.params -- 各操作に対応する今の振る舞い

namespace Claim

variable {s : Repository} {o : Outcome t} {u : t.Use} {v : other.Use}

/-- どの主張にも今外に出ている振る舞いがある。 -/
theorem exists_live (c : Claim s t o) : ∃ b, s.Live b := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ c.used
  obtain ⟨b, hb, _⟩ := c.live a ha
  exact ⟨b, hb⟩

/-- 達成を知らせるなら、習得後に本人が選んだ操作で目的に到達している。 -/
theorem achieved (_ : Claim s t (.success u)) :
    (t.afterLearning u.required).Achieved u.actions := u.achieved

/-- 向かないと知らせる根拠はその試行の未達。ほかの経過まで否定しない。 -/
theorem missed {as tr miss} (_ : Claim s t (.failure as tr miss)) :
    ¬t.meets t.goal (t.result as) := fun h => miss ⟨tr, h⟩

/-- 費用の主張。時間を別に入力させず、達成した記録から読む。 -/
def cost (_ : Claim s t (.success u)) : Cost := u.cost

/-- 初回に劣る道具が何回で逆転するか。比較相手も達成した記録を持ち、
初回の優劣に同じペルソナと目的であることを含める。 -/
structure Reversal (c : Claim s t (.success u)) (v : other.Use) where
  first : (Outcome.success v).Better (.success u) 1 (by decide) -- 初回は相手が優れる
  fast : c.cost.use < v.cost.use -- 一回の利用は短い

variable {c : Claim s t (.success u)}

/-- 同額の回を含めず、初めて相手より総費用が小さくなる回数を知らせる。 -/
def Reversal.count (r : c.Reversal v) : Nat := Journey.crossover c.cost v.cost r.fast

/-- 知らせた回数より前には勝らず、その回から先は必ず勝る。 -/
theorem Reversal.count_le_iff (r : c.Reversal v) (n : Nat) (hn : 0 < n) :
    r.count ≤ n ↔ (Outcome.success u).Better (.success v) n hn := by
  rw [Outcome.better_iff u v r.first.1.1.symm r.first.1.2.1.symm]
  exact Journey.crossover_le_iff r.fast n hn

/-- 初回に逆転したという主張は作れない。 -/
theorem Reversal.one_lt_count (r : c.Reversal v) : 1 < r.count :=
  Nat.lt_of_not_ge fun h => r.first.2 (((r.count_le_iff 1 (by decide)).mp h).1)

/-- 検算。外に出ているものがなければ、試行の結果だけでは主張にならない。 -/
example (h : ∀ b, ¬s.Live b) : ¬Nonempty (Claim s t o) := by
  rintro ⟨claim⟩
  obtain ⟨b, hb⟩ := claim.exists_live
  exact h b hb

/-- 検算。振る舞いの名前が残っていても、以前の実装での記録は使えない。 -/
example {d} (last : s.deployed.getLast? = some d) (changed : t.impl ≠ d.artifact.code) :
    ¬Nonempty (Claim s t o) := by
  rintro ⟨claim⟩
  obtain ⟨d', hd, same⟩ := claim.deployed
  cases Option.some.inj (hd.symm.trans last)
  exact changed same

/-- 検算。習得五分・利用一分と習得一分・利用三分の記録から、三回での逆転を知らせられる。 -/
example (c : Claim s t (.success u)) (v : other.Use) (hp : t.persona = other.persona)
    (hg : t.goal = other.goal) (a : u.cost = ⟨5, 1⟩) (b : v.cost = ⟨1, 3⟩) :
    ∃ r : c.Reversal v, r.count = 3 := by
  have first : (Outcome.success v).Better (.success u) 1 (by decide) := by
    rw [Outcome.better_iff v u hp.symm hg.symm, a, b]
    decide
  have fast : c.cost.use < v.cost.use := by rw [cost, a, b]; decide
  exact ⟨⟨first, fast⟩, by simp [Reversal.count, Journey.crossover, cost, a, b]⟩

/-- 検算。二回目が同額なら、二回で逆転するとは言えない。 -/
example (r : c.Reversal v) (tie : c.cost.total 2 (by decide) = v.cost.total 2 (by decide)) :
    2 < r.count := by
  apply Nat.lt_of_not_ge
  change ¬r.count ≤ 2
  rw [r.count_le_iff 2 (by decide), Outcome.better_iff u v r.first.1.1.symm r.first.1.2.1.symm]
  exact Nat.not_lt_of_ge (Nat.le_of_eq tie.symm)

end Claim
end Knowledge.Promotion
