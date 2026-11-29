import Knowledge.Documentation.Writer.Model

/-! # 読者のモデル

平易さは読者と文書の関係で決まる。専門家には専門用語が近く、初心者には具体的な動作や身近な例が近いことがある。 -/

namespace Knowledge.Documentation

/-- 操作。読む、調べる、前に戻る、推論するなど。 -/
opaque Operation : Type

/-! ## 読者 -/

/-- 読者。ある役割で読む人。読む前の頭の中のモデル、閲覧条件のもとでの読み進め方と、その費用を持つ。
何のために読み、何に答えが要るかは役割（期待）が持ち、読者は実際に読む人の側を持つ。
費用は、時間・語を調べる・誤解を補う・情報を探す・同時に保持するなどの負担を、一つの物差しで測ったもの。
同じ文書から理解にも誤解にも進み得るので、読み進め方は関係にする。
成功確率は、誤解や途中離脱も含めた分布のもとで理解に至る確率で、距離とは分けて評価する。 -/
structure Reader where
  role : Role                                                     -- 役割
  initial : MentalModel                                           -- 読む前の頭の中のモデル
  step : Document → MentalModel → Operation → MentalModel → Prop  -- step e K o K'：文書 e を読み、操作 o でモデルが K から K' に変わる
  stepCost : MentalModel → Operation → MentalModel → Nat          -- 操作一回の費用
  expects : Genre → Prop                            -- 知っている文書の種類
  surprise : Nat                                    -- 知っている種類に従わない文書を読むときの費用
  successProbability : Document → Rat               -- 成功確率

/-! ## 役割と内容をつなぐもの -/

/-- 内容が役割に足りる。役割のどの目的についても、それが求める話題の事柄が内容にある。
求める話題の事柄がなければ、どう並べてどう書いても、その目的は果たせない。
内容は役割より後で定まるので、役割のファイルではなくここに置く。 -/
def Role.Serves (r : Role) (c : Content) : Prop :=
  ∀ g ∈ r.purposes, ∀ t, g.Needs t → ∃ p ∈ c.points, c.topic p = t

/-- `K.Holds p` は「頭の中のモデル `K` が、事柄 `p` を持つ」。読み手に伝わったかどうかは、これで表す。
事柄は内容の側で定まるので、頭の中のモデルのファイルではなくここに置く。 -/
opaque MentalModel.Holds : MentalModel → Point → Prop

namespace Reader

variable (R : Reader)

/-! ## 過程 -/

/-- 過程。読む前の頭の中のモデルから、操作と変わった後のモデルを順に並べたもの。 -/
abbrev Process := List (Operation × MentalModel)

/-- 頭の中のモデルが `K` のときから、過程が文書 `e` のもとで読み進め方として成り立つ。 -/
def Valid (e : Document) : MentalModel → Process → Prop
  | _, [] => True
  | K, (o, K') :: ps => R.step e K o K' ∧ Valid e K' ps

/-- 最後の頭の中のモデル -/
def last : MentalModel → Process → MentalModel
  | K, [] => K
  | _, (_, K') :: ps => last K' ps

/-- 頭の中のモデルが `K` のときからの過程の費用。操作ごとの費用の和。 -/
def cost : MentalModel → Process → Nat
  | _, [] => 0
  | K, (o, K') :: ps => R.stepCost K o K' + cost K' ps

open Classical in
/-- 期待からの逸脱の費用。知っている種類の文書を読むとき、種類に従っていなければかかる。知らない種類なら期待がないのでかからない。 -/
noncomputable def genreCost (e : Document) : Nat :=
  if R.expects e.genre ∧ ¬e.Conforms then R.surprise else 0

/-- 読む費用。読む過程の費用に、期待からの逸脱の費用を加えたもの。 -/
noncomputable def totalCost (e : Document) (p : Process) : Nat :=
  R.cost R.initial p + R.genreCost e

/-- 成功する。読む前の頭の中のモデルから読み進め方として成り立ち、最後に役割の目的に十分に応答できる。 -/
def Successful (e : Document) (p : Process) : Prop :=
  R.Valid e R.initial p ∧ R.role.Understands (last R.initial p)

/-- 伝わる。読む前の頭の中のモデルから読み進め方として成り立つ過程があり、最後のモデルが、
書き手の内容のどの事柄も持つ。書き手と文書の関係（意味を保つ）が文章そのものについて決まるのに対し、
伝わるかは読み手の頭の中で決まる。同じ文書でも、語を知らない読み手には伝わらないことがある。 -/
def Receives (w : Writer) (e : Document) : Prop :=
  ∃ p, R.Valid e R.initial p ∧ ∀ q ∈ w.content.points, (last R.initial p).Holds q

/-! ## 理解までの距離 -/

/-- 理解までの距離が `n` 以下。成功する過程のうち、読む費用が `n` 以下のものがある。
距離は成功過程の費用の下限で、読者が実際に最小の過程を選ぶとは限らない。
成功過程がなければどの `n` でも成り立たず、距離は無限になる。 -/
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

/-- 優先する。同じ書き手の内容について、どちらも意味を保ち、読者 `R` にとって `d₁` の方が理解までの距離が小さい。 -/
def Prefers (w : Writer) (d₁ d₂ : Document) : Prop :=
  w.Faithful d₁ ∧ w.Faithful d₂ ∧ R.DistanceLt d₁ d₂

end Reader

end Knowledge.Documentation
