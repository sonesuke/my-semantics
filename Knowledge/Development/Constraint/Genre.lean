import Knowledge.Development.Constraint.Model
import Knowledge.Development.Requirement.Genre
import Knowledge.Documentation.Model

/-! # 制約のドキュメント

仕様のドキュメントの種類のうち、制約のドキュメント。制約と、その出所と、そこから来る要件を書く。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 何が選べないのか（制約） -/
def Constraint.Reader.Question.constraint : Topic := ⟨"何が選べないのか"⟩

/-- その制約は、どこから来たのか（制約の出所） -/
def Constraint.Reader.Question.origin : Topic := ⟨"その制約は、どこから来たのか"⟩

/-- 制約。何が選べないのかを、具体的に示す。 -/
def Constraint.Move.constraint : Move where
  name := "制約"
  answers t := t = Constraint.Reader.Question.constraint
  style s := s.diction.Concrete

/-- 出所。制約が来る、リポジトリの外のものを、箇条書きで示す。 -/
def Constraint.Move.origin : Move where
  name := "出所"
  answers t := t = Constraint.Reader.Question.origin
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 制約のドキュメントの種類。制約、出所、要件の順に置く。節をまたいで同じ語を使い、言い直さない。 -/
def Constraint.genre : Genre :=
  ⟨[Constraint.Move.constraint, Constraint.Move.origin, Requirement.Move.requirements], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

end Knowledge.Development
