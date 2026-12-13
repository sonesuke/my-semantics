import Knowledge.Development.UseCase.Model
import Knowledge.Documentation.Model

/-! # ユースケースのドキュメント

仕様のドキュメントの種類のうち、ユースケースのドキュメント。要求と、そのユースケースと、それから導かれた要件を書く。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 何をするのか（要求の目的） -/
def UseCase.Reader.Question.act : Topic := ⟨"何をするのか"⟩

/-- どの状態から、誰がどの振る舞いを順に動かすと、どの状態に着くのか（ユースケースの始まりの状態・一歩の列・期待値） -/
def UseCase.Reader.Question.scenario : Topic := ⟨"どの状態から、誰がどの振る舞いを順に動かすと、どの状態に着くのか"⟩

/-- ユースケース。〈アクター〉が〈何か〉する、を示す（要求。〈何か〉は目的）。 -/
def UseCase.Move.useCase : Move where
  name := "ユースケース"
  answers t := t = UseCase.Reader.Question.act
  style s := s.diction.Concrete

/-- シナリオ。ユースケースごとに、名前を小見出しに置き、始まりの状態と、一歩の列（一歩ごとに、操作する者・振る舞いの名前・引数）と、
期待値（終わりの状態）を、言及した因子と水準だけで、箇条書きで示す。振る舞いは名前で参照し、その期待値を書き写さない。 -/
def UseCase.Move.scenario : Move where
  name := "シナリオ"
  answers t := t = UseCase.Reader.Question.scenario
  style s := s.format.SectionPerItem ∧ s.format.Bulleted ∧ s.diction.Concrete

/-- どうなれば実現したと言えるのか（要件） -/
def UseCase.Reader.Question.done : Topic := ⟨"どうなれば実現したと言えるのか"⟩

/-- 要件。ユースケースが実現したと言えるかの条件を、一つずつ、満たされたかを判断できる形で、箇条書きで示す。
機能要件と非機能要件に分けない。 -/
def UseCase.Move.requirements : Move where
  name := "要件"
  answers t := t = UseCase.Reader.Question.done
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- ユースケースのドキュメントの種類。要求、シナリオ、要件の順に置く。節をまたいで同じ語を使い、言い直さない。 -/
def UseCase.genre : Genre :=
  ⟨[UseCase.Move.useCase, UseCase.Move.scenario, UseCase.Move.requirements],
    fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。ユースケースのドキュメントは、ユースケース・シナリオ・要件をこの順に持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "シナリオ", "要件"]) :
    (⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

/-- 検算。期待値の節を置いたユースケースのドキュメントは、種類に従わない（振る舞いの期待値を書き写さず、シナリオで名前を参照する）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "期待値", "要件"]) :
    ¬(⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

/-- 検算。要件だけのユースケースのドキュメントは、種類に従わない（要件は、導いた要求と並べて書く）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要件"]) :
    ¬(⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

end Knowledge.Development
