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
  sectionCost : Section → Nat              -- 節一つを読む費用
  sectionCost_pos : ∀ s, 0 < sectionCost s  -- 節を読む費用は常に正
  expects : Genre → Prop                   -- 知っている文書の種類
  surprise : Nat                           -- 知っている種類に従わない文書を読むときの費用
  lookup : Nat                             -- 知らず、導入もされていない語一つあたりの費用

/-- 読む基本の費用。節ごとの費用の和。 -/
def Reader.baseCost (R : Reader) (d : Document) : Nat :=
  (d.sections.map R.sectionCost).sum

/-- 節一つを読む費用は、読む基本の費用を超えない。 -/
theorem Reader.sectionCost_le_baseCost (R : Reader) {d : Document} {s : Section} (hs : s ∈ d.sections) :
    R.sectionCost s ≤ R.baseCost d := by
  have key : ∀ l : List Section, s ∈ l → R.sectionCost s ≤ (l.map R.sectionCost).sum := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hl with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  exact key _ hs

end Knowledge.Documentation
