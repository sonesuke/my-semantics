import Knowledge.Development.Need.Model
import Knowledge.Development.Behavior.Genre
import Knowledge.Development.Requirement.Genre

/-! # ユースケースのドキュメント

仕様のドキュメントの種類のうち、ユースケースのドキュメント。文書の知識（Documentation）を、要求に当てはめる。
要求と、そのユースケースと、それから導かれた要件は、同じユースケースのドキュメントに書く。ユースケースは振る舞いを畳み込む使い方なので、
ユースケースのドキュメントは、振る舞いを書き写さずに名前で参照し、始まりの状態・振る舞いの列・期待値を書く。
因子と水準の働きは期待される振る舞いのもの（`Behavior.Move.factors`）を、要件の働きは要件のもの（`Requirement.Move.requirements`）を使う。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 何をするのか（要求の目的） -/
def Need.Reader.Question.act : Topic := ⟨"何をするのか"⟩

/-- どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか（ユースケースの始まりの状態・振る舞いの列・期待値） -/
def Need.Reader.Question.flow : Topic := ⟨"どの状態から、どの振る舞いを順に動かすと、どの状態に着くのか"⟩

/-- ユースケース。〈アクター〉が〈何か〉する、を示す（要求。〈何か〉は目的）。 -/
def Need.Move.useCase : Move where
  name := "ユースケース"
  answers t := t = Need.Reader.Question.act
  style s := s.diction.Concrete

/-- 流れ。ユースケースごとに、始まりの状態と、振る舞いの列と、期待値（終わりの状態）を、表で示す。
振る舞いは名前で参照し、その期待値を書き写さない。 -/
def Need.Move.flow : Move where
  name := "流れ"
  answers t := t = Need.Reader.Question.flow
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- ユースケースのドキュメントの種類。要求のあとに、因子と水準と流れを置き、最後に要件を置く。
Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Need.genre : Genre :=
  ⟨[Need.Move.useCase, Behavior.Move.factors, Need.Move.flow, Requirement.Move.requirements],
    fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。ユースケースのドキュメントは、ユースケース・因子と水準・流れ・要件をこの順に持つ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "流れ", "要件"]) :
    (⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

/-- 検算。期待値の節を置いたユースケースのドキュメントは、種類に従わない（振る舞いの期待値を書き写さず、流れで名前を参照する）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["ユースケース", "因子と水準", "期待値", "要件"]) :
    ¬(⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

/-- 検算。要件だけのユースケースのドキュメントは、種類に従わない（要件は、導いた要求と並べて書く）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要件"]) :
    ¬(⟨Need.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Need.genre, h]; decide

end Knowledge.Development
