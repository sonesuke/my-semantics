import Knowledge.Development.Requirement.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Development.Source.Model

/-! # 設計ルールのモデル

設計ルールは、ソースが従う決まり。要件と制約から決まる。 -/

namespace Knowledge.Development

/-- 設計ルール。ソースが従う決まり。要件でも振る舞いでもない。
ルールは各ソースの書き方（コードとコメント）についての決まりなので、振る舞いと違いソース一つずつを相手にする。 -/
structure Rule where
  ConformedBy : Source → Prop  -- ソース一つがルールに適合する

/-- 設計ルールの出どころ。設計ルールは、要件か制約から決まる。 -/
inductive Rule.Basis where
  | requirement (r : Requirement)  -- 要件
  | constraint (c : Constraint)    -- 制約

/-! ## 設計ルールのドキュメント

仕様のドキュメントの種類のうち、設計ルールのドキュメント。文書の知識（Documentation）を、設計ルールに当てはめる。 -/

section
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

end

end Knowledge.Development
