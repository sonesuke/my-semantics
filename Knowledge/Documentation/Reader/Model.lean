import Knowledge.Documentation.Document.Model
import Knowledge.Documentation.Reader.Role.Model

/-! # 読者のモデル

読者は、ある役割で文書を読み、頭の中のモデルを変えていく。平易さは読者と文書の関係で決まる。 -/

namespace Knowledge.Documentation

/-- 操作。読む、調べる、前に戻る、推論するなど。 -/
opaque Operation : Type

/-! ## 読者 -/

/-- 読者。ある役割で読む人。同じ文書から理解にも誤解にも進み得るので、読み進め方は関係にする。
費用は、時間・語を調べる・誤解を補う・情報を探す・同時に保持するなどの負担を、一つの物差しで測ったもの。 -/
structure Reader where
  role : Role                                                     -- 役割
  initial : MentalModel                                           -- 読む前の頭の中のモデル
  step : Document → MentalModel → Operation → MentalModel → Prop  -- step e K o K'：文書 e を読み、操作 o でモデルが K から K' に変わる
  stepCost : MentalModel → Operation → MentalModel → Nat          -- 操作一回の費用
  expects : Genre → Prop                                          -- 知っている文書の種類
  surprise : Nat                                                  -- 知っている種類に従わない文書を読むときの費用
  successProbability : Document → Rat                             -- 成功確率（誤解や途中離脱も含めて理解に至る確率。距離とは別に評価する）

namespace Reader

variable (R : Reader)

/-! ## 過程 -/

/-- 過程。操作と、変わった後のモデルを順に並べたもの。 -/
abbrev Process := List (Operation × MentalModel)

/-- モデル `K` から、過程が文書 `e` のもとで読み進め方として成り立つ。 -/
def Valid (e : Document) : MentalModel → Process → Prop
  | _, [] => True
  | K, (o, K') :: ps => R.step e K o K' ∧ Valid e K' ps

/-- 最後のモデル -/
def last : MentalModel → Process → MentalModel
  | K, [] => K
  | _, (_, K') :: ps => last K' ps

/-- モデル `K` からの過程の費用。操作ごとの費用の和。 -/
def cost : MentalModel → Process → Nat
  | _, [] => 0
  | K, (o, K') :: ps => R.stepCost K o K' + cost K' ps

open Classical in
/-- 期待からの逸脱の費用。知っている種類の文書が種類に従っていなければかかる。 -/
noncomputable def genreCost (e : Document) : Nat :=
  if R.expects e.genre ∧ ¬e.Conforms then R.surprise else 0

/-- 読む費用。読む過程の費用に、期待からの逸脱の費用を加えたもの。 -/
noncomputable def totalCost (e : Document) (p : Process) : Nat :=
  R.cost R.initial p + R.genreCost e

/-- 成功する。読み進め方として成り立ち、最後に役割の目的に十分に応答できる。 -/
def Successful (e : Document) (p : Process) : Prop :=
  R.Valid e R.initial p ∧ R.role.Fulfilled (last R.initial p)

/-! ## 理解までの距離 -/

/-- 理解までの距離が `n` 以下。成功する過程のうち、読む費用が `n` 以下のものがある。
距離は成功過程の費用の下限で、読者が実際に最小の過程を選ぶとは限らない。成功過程がなければ距離は無限になる。 -/
def Within (e : Document) (n : Nat) : Prop :=
  ∃ p, R.Successful e p ∧ R.totalCost e p ≤ n

/-- 理解できる経路がある。距離が有限である。 -/
def Reachable (e : Document) : Prop :=
  ∃ n, R.Within e n

/-- 距離が大きくない。`e₁` の距離は `e₂` の距離以下である。 -/
def DistanceLe (e₁ e₂ : Document) : Prop :=
  ∀ n, R.Within e₂ n → R.Within e₁ n

/-- 距離が小さい。`e₁` の距離は `e₂` の距離より小さい。 -/
def DistanceLt (e₁ e₂ : Document) : Prop :=
  ∃ n, R.Within e₁ n ∧ ¬R.Within e₂ n

end Reader

end Knowledge.Documentation
