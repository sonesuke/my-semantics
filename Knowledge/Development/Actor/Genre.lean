import Knowledge.Development.Actor.Model
import Knowledge.Documentation.Model

/-! # アクターのドキュメントの種類

仕様のドキュメントの種類のうち、アクターのドキュメント。文書の知識（Documentation）を、アクターに当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 誰が成果物を使うのか（アクター） -/
def Actor.Reader.Question.who : Topic := ⟨"誰が成果物を使うのか"⟩

/-- アクター。誰が成果物を使うのかを、具体的に示す。 -/
def Actor.Move.actor : Move where
  name := "アクター"
  answers t := t = Actor.Reader.Question.who
  style s := s.diction.Concrete

/-- アクターのドキュメントの種類。Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Actor.genre : Genre :=
  ⟨[Actor.Move.actor], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

end Knowledge.Development
