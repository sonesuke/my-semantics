import Knowledge.Discipline.Model
import Knowledge.Documentation.Document.Model
import Knowledge.Documentation.Role.Model
import Knowledge.Documentation.Reader.MentalModel.Model

/-! # 読者のモデル

読者は、ある役割で文書を読み、頭の中にモデルを作る。 -/

namespace Knowledge.Documentation

open Knowledge.InformationArchitecture (Block)

open Knowledge.Discipline (NoWorse)

/-- 読者。ある役割で読む人。同じ文書から理解にも誤解にも進み得るので、読み終えたモデルは関係にする。
費用は、時間・情報を探す・誤解を補う・同時に保持するなどの負担を、一つの物差しで測ったもの。 -/
structure Reader where
  role : Role                              -- 役割
  initial : MentalModel                    -- 読む前の頭の中のモデル
  reads : Document → MentalModel → Prop    -- reads e K：文書 e を読み終えたモデルが K になり得る
  headingCost : String → Nat               -- 見出し一つを読む費用
  headingCost_pos : ∀ h, 0 < headingCost h  -- 見出しを読む費用は常に正
  bodyCost : Body → Nat                    -- 本文一つを読む費用
  expects : Genre → Prop                   -- 知っている文書の種類
  surprise : Nat                           -- 知っている種類に従わない文書を読むときの費用
  lookup : Nat                             -- 知らず、導入もされていない語一つあたりの費用

/-- 節（ブロック）を読む費用。見出しは必ず読み、見出しで止まれないときだけ、本文と下の節も読む（`Block.cost`）。
書かれた形どおりに読む人の費用である。 -/
noncomputable def Reader.blockCost (R : Reader) (s : Section) : Nat :=
  Block.cost R.headingCost R.bodyCost s

/-- 節を読む費用は常に正。見出しは必ず読むため。 -/
theorem Reader.blockCost_pos (R : Reader) (s : Section) : 0 < R.blockCost s :=
  Nat.lt_of_lt_of_le (R.headingCost_pos s.heading) (Block.heading_le_cost _ _ s)

/-- よく構造化された、本文を読ませない節は、同じ見出しのどの節より、読む費用が大きくない（程度）。
読む費用が見出しを読む費用に等しく（`Block.cost_of_wellStructured`）、見出しはどの節でも必ず読むため。 -/
theorem Reader.blockCost_of_wellStructured (R : Reader) {s s' : Section} (hw : s.WellStructured)
    (hs : s.intent = some .skip) (hh : s'.heading = s.heading) : NoWorse R.blockCost s s' := by
  show R.blockCost s ≤ R.blockCost s'
  rw [Reader.blockCost, Block.cost_of_wellStructured _ _ hw hs, ← hh]
  exact Block.heading_le_cost _ _ s'

/-- ブロックの木の費用。文書の節（ブロックの木）をそれぞれ読む費用の和。 -/
noncomputable def Reader.treeCost (R : Reader) (d : Document) : Nat :=
  (d.sections.map R.blockCost).sum

/-- 節一つを読む費用は、ブロックの木の費用を超えない。 -/
theorem Reader.blockCost_le_treeCost (R : Reader) {d : Document} {s : Section} (hs : s ∈ d.sections) :
    R.blockCost s ≤ R.treeCost d := by
  have key : ∀ l : List Section, s ∈ l → R.blockCost s ≤ (l.map R.blockCost).sum := by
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
