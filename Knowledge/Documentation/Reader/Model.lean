import Knowledge.Documentation.Document.Model
import Knowledge.Documentation.Reader.Role.Model
import Knowledge.Documentation.Reader.MentalModel.Model

/-! # 読者のモデル

読者は、ある役割で文書を読み、頭の中にモデルを作る。 -/

namespace Knowledge.Documentation

/-- 読者。ある役割で読む人。同じ文書から理解にも誤解にも進み得るので、読み終えたモデルは関係にする。
費用は、時間・情報を探す・誤解を補う・同時に保持するなどの負担を、一つの物差しで測ったもの。 -/
structure Reader where
  role : Role                              -- 役割
  initial : MentalModel                    -- 読む前の頭の中のモデル
  reads : Document → MentalModel → Prop    -- reads e K：文書 e を読み終えたモデルが K になり得る
  baseCost : Document → Nat                -- 読む基本の費用
  expects : Genre → Prop                   -- 知っている文書の種類
  surprise : Nat                           -- 知っている種類に従わない文書を読むときの費用
  lookup : Nat                             -- 知らず、導入もされていない語一つあたりの費用

end Knowledge.Documentation
