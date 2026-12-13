import Knowledge.Development.Constraint.Model
import Knowledge.Development.Requirement.Genre
import Knowledge.Documentation.Model

/-! # 制約のドキュメント

仕様のドキュメントの種類のうち、制約のドキュメント。文書の知識（Documentation）を、制約に当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 何が選べないのか（制約） -/
def Constraint.Reader.Question.constraint : Topic := ⟨"何が選べないのか"⟩

/-- 制約。何が選べないのかを、具体的に示す。 -/
def Constraint.Move.constraint : Move where
  name := "制約"
  answers t := t = Constraint.Reader.Question.constraint
  style s := s.diction.Concrete

/-- 制約のドキュメントの種類。制約、要件の順に置く。節をまたいで同じ語を使い、言い直さない。 -/
def Constraint.genre : Genre :=
  ⟨[Constraint.Move.constraint, Requirement.Move.requirements], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

end Knowledge.Development
