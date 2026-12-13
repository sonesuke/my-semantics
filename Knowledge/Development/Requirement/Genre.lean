import Knowledge.Development.Requirement.Model
import Knowledge.Documentation.Model

/-! # 要件の働き

要件は、それを導いた要求と同じユースケースのドキュメントに書く（`Need.genre`）。ここには、その節の働きを置く。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- どうなれば実現したと言えるのか（要件） -/
def Requirement.Reader.Question.done : Topic := ⟨"どうなれば実現したと言えるのか"⟩

/-- 要件。ユースケースが実現したと言えるかの条件を、一つずつ、満たされたかを判断できる形で、箇条書きで示す。
機能要件と非機能要件に分けない。 -/
def Requirement.Move.requirements : Move where
  name := "要件"
  answers t := t = Requirement.Reader.Question.done
  style s := s.diction.Concrete ∧ s.format.Bulleted

end Knowledge.Development
