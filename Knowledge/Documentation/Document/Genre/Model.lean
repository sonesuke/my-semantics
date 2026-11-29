import Knowledge.Documentation.Document.Section

/-! # 文書の種類のモデル -/

namespace Knowledge.Documentation

/-- 文書の種類。提案書、PREP法、PRなど。読者が種類に対して持つ期待（何がどの順にあり、何は無いこともあるか）を表す。
働きの並びを持ち、並びの順番がそのまま節の順番になる。省いてよいかは働きが持つ。
節ごとの文体は働きが持つので、種類は節をまたいだ文体だけを持つ。 -/
structure Genre where
  moves : List Move             -- 働きの並び
  style : List Style → Prop     -- 節をまたいだ文体が満たすべき決まり
  place : Topic → Move → Prop   -- 内容を節にする方針：その話題の事柄を、その働きの節に置いてよい

/-- 話題と同じ名前の働きの節に置く方針。話題と働きが一対一に対応する種類で使う。 -/
def Genre.sameName (t : Topic) (m : Move) : Prop :=
  t.name = m.name

/-- 並びに従う。節の働きは種類の働きの並びの順に沿って並び、省いてはいけない働きの節をすべて含む。
並びにない働きの節は置けない。働きは名前で比べる。 -/
def Genre.Ordered (g : Genre) (ss : List Section) : Prop :=
  (ss.map (·.move.name)).Sublist (g.moves.map (·.name)) ∧
    ∀ m ∈ g.moves, m.optional = false → m.name ∈ ss.map (·.move.name)

end Knowledge.Documentation
