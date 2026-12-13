import Knowledge.Development.Requirement.Model
import Knowledge.Documentation.Model

/-! # 要件の節

要件は、出どころ（振る舞いか制約）のドキュメントに書く。ここには、その節の働きを置く。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- どうなれば満たされたと言えるのか（要件） -/
def Requirement.Reader.Question.done : Topic := ⟨"どうなれば満たされたと言えるのか"⟩

/-- 要件。出どころから来る要件を、一つずつ、満たされたかを判断できる形で、箇条書きで示す。要件のない出どころもあるので、省いてよい。 -/
def Requirement.Move.requirements : Move where
  name := "要件"
  answers t := t = Requirement.Reader.Question.done
  style s := s.diction.Concrete ∧ s.format.Bulleted
  optional := true

end Knowledge.Development
