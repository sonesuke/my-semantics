import Knowledge.Documentation.Model

/-! # 制約のモデル

制約は、システムに対する、選べない条件。要求と並ぶ断面の基礎で、ほかの何かから導かれない。
設計ルールは、要件と制約から決まる。作業に対する条件（リファクタリングは仕様を変えない、など）は縛りと呼び、制約とは呼ばない。 -/

namespace Knowledge.Development

/-- 制約。システムに対する、選べない条件（「正本は Lean で書く」「一人で開発する」など）。
ほかの何かから導かれないので、成果物は、制約が何から来たかを持たない。 -/
opaque Constraint : Type

/-! ## 制約のドキュメント

仕様のドキュメントの種類のうち、制約のドキュメント。文書の知識（Documentation）を、制約に当てはめる。 -/

section
open Knowledge.Documentation

/-- 何が選べないのか（制約） -/
def Constraint.Reader.Question.constraint : Topic := ⟨"何が選べないのか"⟩

/-- 制約。何が選べないのかを、具体的に示す。 -/
def Constraint.Move.constraint : Move where
  name := "制約"
  answers t := t = Constraint.Reader.Question.constraint
  style s := s.diction.Concrete

/-- 制約のドキュメントの種類。Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Constraint.genre : Genre :=
  ⟨[Constraint.Move.constraint], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

end

end Knowledge.Development
