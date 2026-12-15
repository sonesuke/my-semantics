import Knowledge.Development.Persona.Use

/-! # 習得と利用の費用 -/

namespace Knowledge.Development

/-- 同じ単位で測った時間。利用回数を変えても習得は一度で済むので、二つに分ける。 -/
structure Validation.Cost where
  learning : Nat -- 習得時間
  use : Nat      -- 一回の利用時間

/-- 達成した利用結果から費用を読む。操作に費やした時間は経過に含まれるので手数は足さない。 -/
def Persona.Trial.Use.cost {fs : List Factor} {t : Persona.Trial fs} (u : t.Use) :
    Validation.Cost :=
  ⟨u.learnedAt, u.achievedAt - u.startedAt⟩

namespace Validation.Cost

/-- 一度の習得後に毎回同じ時間で達成するときの総費用。使わない場合は対象外。 -/
def total (c : Validation.Cost) (n : Nat) (_ : 0 < n) : Nat :=
  c.learning + n * c.use

/-- 習得と一回の利用のどちらも長くなければ、どの正の利用回数でも総費用は大きくならない。 -/
theorem total_le {a b : Validation.Cost} (hl : a.learning ≤ b.learning) (hu : a.use ≤ b.use)
    (n : Nat) (hn : 0 < n) : a.total n hn ≤ b.total n hn :=
  Nat.add_le_add hl (Nat.mul_le_mul_left n hu)

/-- 一回なら、総費用に習得後の空き時間を戻すと達成時刻に一致する。 -/
theorem total_one {fs : List Factor} {t : Persona.Trial fs} (u : t.Use) :
    u.cost.total 1 (by decide) + (u.startedAt - u.learnedAt) = u.achievedAt := by
  simp [total, Persona.Trial.Use.cost]
  have := u.ready
  have := u.ordered
  omega

/-- 一回の利用が短いとき、累積の短縮時間が習得時間の差を超えると優劣が決まる。 -/
theorem cheaper_iff {a b : Validation.Cost} (hu : a.use < b.use)
    (n : Nat) (hn : 0 < n) :
    a.total n hn < b.total n hn ↔ a.learning - b.learning < n * (b.use - a.use) := by
  have h := Nat.mul_lt_mul_of_pos_left hu hn
  rw [total, total, Nat.mul_sub]
  omega

end Validation.Cost
end Knowledge.Development
