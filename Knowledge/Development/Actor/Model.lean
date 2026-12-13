import Knowledge.Documentation.Model

/-! # アクターのモデル

アクターは、システムの外にいて、成果物を使う者（人や、別のシステム）の種類である。システムの状態を形づくる因子とは別の種類のもので、
`Development/` のほかの節に依存しない。システムがアクターの一員を知るかどうかは使い方による。知るときの、因子の水準との対応は、
ユースケースの側に置く（`Actor.Known`）。 -/

namespace Knowledge.Development

/-- アクターの一員の中身。 -/
opaque Actor.Member.impl : NonemptyType

/-- アクターの一員。アクターに属する、具体的な使う者（利用者の john など）。 -/
abbrev Actor.Member : Type := Actor.Member.impl.type

instance : Nonempty Actor.Member := Actor.Member.impl.property

/-- アクター。成果物を使う者の種類（利用者 = {john, alice, bob}）。名前と、その一員を持つ。
因子（状態を形づくる変数）にしないのは、システムが、アクターの一員が誰かを、いつも知るわけではないため（送る前のシステムは、
誰が操作しているかを知らない）。「誰が」を因子にすると、意味のない組み合わせが出る。 -/
structure Actor where
  name : String                 -- 名前
  members : List Actor.Member   -- 一員

/-! ## アクターのドキュメント

仕様のドキュメントの種類のうち、アクターのドキュメント。文書の知識（Documentation）を、アクターに当てはめる。 -/

section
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

end

end Knowledge.Development
