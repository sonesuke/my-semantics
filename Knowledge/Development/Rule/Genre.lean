import Knowledge.Development.Rule.Model
import Knowledge.Documentation.Model

/-! # ルールのドキュメント

仕様のドキュメントの種類のうち、ルール（設計ルールと運用ルール）のドキュメント。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- ソースや運用は、何に従うのか（ルール） -/
def Rule.Reader.Question.rule : Topic := ⟨"ソースや運用は、何に従うのか"⟩

/-- そのルールは、どの要件から決まったのか（ルールの出どころ `Artifact.ruleBasis`） -/
def Rule.Reader.Question.ruleBasis : Topic := ⟨"そのルールは、どの要件から決まったのか"⟩

/-- なぜ、そのルールにしたのか（ルールの判断 `Artifact.ruleJudgment`）。今そのルールである理由で、決めた経緯ではない。 -/
def Rule.Reader.Question.judgment : Topic := ⟨"なぜ、そのルールにしたのか"⟩

/-- ルール。ソースや運用が何に従うのかを、設計ルールか運用ルールかを添えて、具体的に示す。 -/
def Rule.Move.rule : Move where
  name := "ルール"
  answers t := t = Rule.Reader.Question.rule
  style s := s.diction.Concrete

/-- 出どころ。ルールを決めた要件を、箇条書きで示す（`Artifact.RulesGrounded`）。判断だけで立つルールには出どころがないので、省いてよい。 -/
def Rule.Move.ruleBasis : Move where
  name := "出どころ"
  answers t := t = Rule.Reader.Question.ruleBasis
  style s := s.format.Bulleted
  optional := true

/-- 判断。なぜ、そのルールにしたのかを示す（`Artifact.RulesJudged`）。出どころがあれば、その要件からそのルールにした理由を、なければ、判断そのものを理由として書く。 -/
def Rule.Move.judgment : Move where
  name := "判断"
  answers t := t = Rule.Reader.Question.judgment
  style s := s.diction.Concrete

/-- ルールのドキュメントの種類。ルール、出どころ（省いてよい）、判断の順に置く。節をまたいで同じ語を使い、言い直さない。 -/
def Rule.genre : Genre :=
  ⟨[Rule.Move.rule, Rule.Move.ruleBasis, Rule.Move.judgment], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。判断だけで立つルールのドキュメントは、出どころを省いても、種類に従う。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ルール", "判断"]) :
    (⟨Rule.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Rule.genre, h]; decide

/-- 検算。ルールのドキュメントは、判断を省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ルール", "出どころ"]) :
    ¬(⟨Rule.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Rule.genre, h]; decide

end Knowledge.Development
