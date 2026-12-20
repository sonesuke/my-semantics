import Knowledge.Documentation.Model

/-! # まだ使っていない人が目的を達成するまで -/

namespace Knowledge.Promotion

/-- 段階。使い始めても目的がかなうとは限らないので、最後の二つを分ける。 -/
inductive Stage where
  | unaware
  | aware
  | considering
  | usingProduct
  | achieved
  deriving DecidableEq

/-- 知らないところから何歩進んだか。離れた時点を比べる。 -/
def Stage.rank : Stage → Nat
  | .unaware => 0
  | .aware => 1
  | .considering => 2
  | .usingProduct => 3
  | .achieved => 4

/-- 出会う場所。一歩の前後を持たせ、途中の段階を飛ばせないようにする。
時間は利用の時計と同じ単位で、利用そのものにかかる時間は除く。 -/
structure Place where
  name : String -- 出会う場所の名前
  before : Stage -- 出会う前
  after : Stage -- 出会った後
  advances : after.rank = before.rank + 1 -- 一段だけ進む
  search : Nat -- 探す時間
  reading : Nat -- 読む時間

/-- 文書に出会う場合。読者の負担を時間に換算する物差しを指定する。 -/
noncomputable def Place.document (name : String) (a b : Stage) (h : b.rank = a.rank + 1)
    (search : Nat) (reader : Documentation.Reader) (doc : Documentation.Document)
    (time : Nat → Nat) : Place :=
  ⟨name, a, b, h, search, time (reader.totalCost doc)⟩

/-- 検算。知っただけでは使っている段階に進まない。 -/
example (p : Place) (h : p.before = .aware) : p.after ≠ .usingProduct := by
  intro he
  have := p.advances
  simp [h, he, Stage.rank] at this

end Knowledge.Promotion
