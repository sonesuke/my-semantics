import Knowledge.Development.UseCase.Model
import Knowledge.Documentation.Model

/-! # ユースケースのドキュメント

仕様のドキュメントの種類のうち、ユースケースのドキュメント。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 誰のどの目的のために、どの状態から、誰がどの振る舞いを順に動かすと、どの状態に着くのか（ユースケースの主体・目的・始まりの状態・一歩の列・期待値） -/
def UseCase.Reader.Question.scenario : Topic := ⟨"誰のどの目的のために、どの状態から、誰がどの振る舞いを順に動かすと、どの状態に着くのか"⟩

/-- シナリオ。ユースケースごとに、名前を小見出しに置き、主体と目的、始まりの状態と、一歩の列（一歩ごとに、操作する者・振る舞いの名前・引数）と、
期待値（終わりの状態）を、言及した因子と水準だけで、箇条書きで示す。振る舞いは名前で参照し、その期待値を書き写さない。 -/
def UseCase.Move.scenario : Move where
  name := "シナリオ"
  answers t := t = UseCase.Reader.Question.scenario
  style s := s.format.SectionPerItem ∧ s.format.Bulleted ∧ s.diction.Concrete

/-- ユースケースのドキュメントの種類。シナリオを置く。節をまたいで同じ語を使い、言い直さない。 -/
def UseCase.genre : Genre :=
  ⟨[UseCase.Move.scenario], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。ユースケースのドキュメントは、シナリオを持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["シナリオ"]) :
    (⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

/-- 検算。期待値の節を置いたユースケースのドキュメントは、種類に従わない（振る舞いの期待値を書き写さず、シナリオで名前を参照する）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["シナリオ", "期待値"]) :
    ¬(⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

/-- 検算。要件の節を置いたユースケースのドキュメントは、種類に従わない（要件は、振る舞いか制約のドキュメントに書く）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["シナリオ", "要件"]) :
    ¬(⟨UseCase.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, UseCase.genre, h]; decide

end Knowledge.Development
