import Knowledge.Promotion.Journey.Model

/-! # 離れるまでの費用と、達成を繰り返すときの費用 -/

namespace Knowledge.Promotion.Journey

open Development

variable {fs : List Factor} {t : Persona.Trial fs} (j : Journey t)

/-- その段階までに探して読んだ分。離れた後の場所は数えない。 -/
def spent (s : Stage) : Nat :=
  ((j.places.take s.rank).map fun p => p.search + p.reading).sum

/-- 同じ道筋なら、より早く離れた人が余計に払うことはない。 -/
theorem spent_mono {a b : Stage} (h : a.rank ≤ b.rank) : j.spent a ≤ j.spent b := by
  unfold spent
  have eq := List.take_append_drop a.rank (j.places.take b.rank)
  rw [List.take_take, Nat.min_eq_left h] at eq
  conv => rhs; rw [← eq, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- 合わない人の離脱を比べる。道筋を変えると短くても高くつくので、早さと費用をともに比べる。 -/
def End.NoWorseExit {j k : Journey t} (x : j.End) (y : k.End) : Prop :=
  x.Success ∧ y.Success ∧ match x, y with
    | .left a .., .left b .. => Discipline.NoWorse Stage.rank a b ∧ j.spent a ≤ k.spent b
    | _, _ => False

/-- 同じ道筋で合わない人を早く降ろすと、費用が同じでも早さで優れる。 -/
theorem End.earlier {j : Journey t} (h : ¬j.Fits) {a b : Stage} (lt : a.rank < b.rank)
    (pa : Route .unaware (j.places.take a.rank) a) (pb : Route .unaware (j.places.take b.rank) b)
    (eb : b.rank < Stage.usingProduct.rank) :
    End.NoWorseExit (j := j) (k := j) (.left a pa (Nat.lt_trans lt eb)) (.left b pb eb) ∧
    ¬End.NoWorseExit (j := j) (k := j) (.left b pb eb) (.left a pa (Nat.lt_trans lt eb)) :=
  ⟨⟨h, h, Nat.le_of_lt lt, j.spent_mono (Nat.le_of_lt lt)⟩, fun rev => Nat.not_le_of_lt lt rev.2.2.1⟩

/-- 利用の時計とは別に測った探索と読解を、一度だけ習得に加える。 -/
def cost (base : Validation.Cost) : Validation.Cost :=
  { base with learning := base.learning + j.spent .achieved }

/-- 達成を何度繰り返しても、増えるのは最初に払った分だけ。 -/
theorem total (u : t.Use) (n : Nat) (hn : 0 < n) :
    (j.cost u.cost).total n hn = u.cost.total n hn + j.spent .achieved := by
  simp only [cost, Validation.Cost.total]
  omega

/-- 一回の利用が短い側が初めて厳密に安くなる回数。同額の回は含めない。 -/
def crossover (a b : Validation.Cost) (_ : a.use < b.use) : Nat :=
  (a.learning - b.learning) / (b.use - a.use) + 1

/-- その回から先で、かつそのときに限り総費用が小さい。 -/
theorem crossover_le_iff {a b : Validation.Cost} (fast : a.use < b.use) (n : Nat) (hn : 0 < n) :
    crossover a b fast ≤ n ↔ a.total n hn < b.total n hn := by
  rw [Validation.Cost.cheaper_iff fast, crossover, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul
    (Nat.sub_pos_of_lt fast)]

/-- 利用と比較相手を固定すれば、探して読む費用が増えても逆転は早まらない。 -/
theorem crossover_mono {j k : Journey t} (a b : Validation.Cost) (fast : a.use < b.use)
    (h : j.spent .achieved ≤ k.spent .achieved) :
    crossover (j.cost a) b fast ≤ crossover (k.cost a) b fast :=
  Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_left h _) _))

/-- 検算。習得の差が四で一回に二ずつ縮めると、二回目は同額で三回目に逆転する。 -/
example : crossover ⟨5, 1⟩ ⟨1, 3⟩ (by decide) = 3 := by decide

/-- 検算。検索と読解に一分ずつ追加すると、同じ利用でも四回目まで延びる。 -/
example (t : Persona.Trial fs) :
    let a : Place := ⟨"検索結果", .unaware, .aware, rfl, 1, 1⟩
    let b : Place := ⟨"紹介記事", .aware, .considering, rfl, 0, 0⟩
    let c : Place := ⟨"手引き", .considering, .usingProduct, rfl, 0, 0⟩
    let d : Place := ⟨"集計結果", .usingProduct, .achieved, rfl, 0, 0⟩
    let j : Journey t :=
      ⟨[a, b, c, d], .step a (.step b (.step c (.step d (.stop .achieved))))⟩
    crossover (j.cost ⟨5, 1⟩) ⟨1, 3⟩ (show 1 < 3 by decide) = 4 := by
  simp [crossover, cost, spent, Stage.rank]

end Knowledge.Promotion.Journey
