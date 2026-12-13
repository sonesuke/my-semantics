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

/-- ルール。ソースや運用が何に従うのかを、設計ルールか運用ルールかを添えて、具体的に示す。 -/
def Rule.Move.rule : Move where
  name := "ルール"
  answers t := t = Rule.Reader.Question.rule
  style s := s.diction.Concrete

/-- 出どころ。ルールを決めた要件を、箇条書きで示す（`Artifact.RulesGrounded`）。 -/
def Rule.Move.ruleBasis : Move where
  name := "出どころ"
  answers t := t = Rule.Reader.Question.ruleBasis
  style s := s.format.Bulleted

/-- ルールのドキュメントの種類。ルールのあとに出どころを置く。節をまたいで同じ語を使い、言い直さない。 -/
def Rule.genre : Genre :=
  ⟨[Rule.Move.rule, Rule.Move.ruleBasis], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。ルールのドキュメントは、出どころを省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ルール"]) :
    ¬(⟨Rule.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Rule.genre, h]; decide

end Knowledge.Development
