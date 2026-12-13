import Knowledge.Development.Rule.Model
import Knowledge.Documentation.Model

/-! # 設計ルールのドキュメント

仕様のドキュメントの種類のうち、設計ルールのドキュメント。文書の知識（Documentation）を、設計ルールに当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- ソースは何に従うのか（設計ルール） -/
def Rule.Reader.Question.rule : Topic := ⟨"ソースは何に従うのか"⟩

/-- その設計ルールは、どの要件や制約から決まったのか（設計ルールの出どころ `Artifact.ruleBasis`） -/
def Rule.Reader.Question.ruleBasis : Topic := ⟨"その設計ルールは、どの要件や制約から決まったのか"⟩

/-- 設計ルール。ソースが何に従うのかを、具体的に示す。 -/
def Rule.Move.rule : Move where
  name := "設計ルール"
  answers t := t = Rule.Reader.Question.rule
  style s := s.diction.Concrete

/-- 出どころ。設計ルールを決めた要件や制約を、箇条書きで示す（`Artifact.RulesGrounded`）。 -/
def Rule.Move.ruleBasis : Move where
  name := "出どころ"
  answers t := t = Rule.Reader.Question.ruleBasis
  style s := s.format.Bulleted

/-- 設計ルールのドキュメントの種類。ルールのあとに出どころを置く。
Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Rule.genre : Genre :=
  ⟨[Rule.Move.rule, Rule.Move.ruleBasis], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。設計ルールのドキュメントは、出どころを省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["設計ルール"]) :
    ¬(⟨Rule.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Rule.genre, h]; decide

end Knowledge.Development
