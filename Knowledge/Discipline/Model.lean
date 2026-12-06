import Knowledge.Discipline.Justification.Model

/-! # 規則の強さのモデル

規則は、どの強さで持つかを選ぶ。強い順に、型・条件・逸脱＋理由・程度の四つの段がある。
段ごとの規則の持ち方を、ここに一度だけ定める。規則はどれも、この持ち方のどれかで定め、段が定義の中に現れるようにする。

段の選び方：
- トレードオフがなければ、型か条件にする。型で表せるなら、条件ではなく型に寄せる。
- 守るか破るかの二択のトレードオフがあるなら、逸脱＋理由にする。
- 線を引くと恣意的になるなら、程度にする。

段は変わりうる。トレードオフが見つかれば弱い段へ、機械で判定できるようになれば強い段へ移す。

判定する者は、機械か人である。機械が判定できる規則は、`DecidablePred` のインスタンスを持つ。
機械の判定は人の判定より安いので、機械で判定できる部分を増やす向きにある。 -/

namespace Knowledge.Discipline

variable {α : Type}

/-! ## 型 -/

/-- 型の段。規則 `P` を満たすものしか表せない。破った状態は、そもそも書けない。 -/
abbrev Typed (P : α → Prop) : Type := {x : α // P x}

/-! ## 条件 -/

/-- 条件の段。規則 `P` を満たさなければ受け入れない。破った状態は表せるが、判定で落とす。理由を書いても通らない。 -/
abbrev Accepts (P : α → Prop) (x : α) : Prop := P x

/-! ## 逸脱＋理由 -/

/-- 逸脱＋理由の段。規則 `P` を満たすか、満たさない理由を持つ。`Reason j` は「`j` が、満たさない理由として添えられている」。
理由を持つことまでを言い、理由が妥当か（`Justification.Sound`）は、人が別に判定する。 -/
abbrev Admits (P : Prop) (Reason : Justification → Prop) : Prop := P ∨ ∃ j, Reason j

/-! ## 程度 -/

/-- 程度の段。`x` は `y` より費用が大きくない。費用で比べるだけで、線を引かない。 -/
abbrev NoWorse (cost : α → Nat) (x y : α) : Prop := cost x ≤ cost y

/-- 基準と比べる程度。`x` の費用は、基準 `base` より大きくない。
程度には線を引かないが、基準（既定路線の見積もりなど）との比較だけは、`Admits` に乗せて逸脱の段に持ち込める。 -/
abbrev NoWorseThan (cost : α → Nat) (base : Nat) (x : α) : Prop := cost x ≤ base

/-! ## 段の並び -/

/-- 型で表したものは、条件を満たす。 -/
theorem Typed.accepts {P : α → Prop} (x : Typed P) : Accepts P x.val :=
  x.property

/-- 条件を満たすものは、理由なしで逸脱の段を通る。どんな理由の添え方 `Reason` でも、理由を一つも持たなくてよい。 -/
theorem Accepts.admits {P : α → Prop} {x : α} (h : Accepts P x) (Reason : Justification → Prop) :
    Admits (P x) Reason :=
  .inl h

end Knowledge.Discipline
