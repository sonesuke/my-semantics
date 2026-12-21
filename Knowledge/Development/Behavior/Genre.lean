import Knowledge.Development.Behavior.Model
import Knowledge.Development.Requirement.Genre
import Knowledge.Documentation.Model

/-! # 期待される振る舞いのドキュメント

仕様のドキュメントの種類のうち、期待される振る舞いのドキュメント。文書の知識（Documentation）を、期待される振る舞いに当てはめる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 状態と引数は何でできていて、それぞれどの値をとるのか（期待される振る舞いの因子と水準） -/
def Behavior.Reader.Question.factors : Topic := ⟨"状態と引数は何でできていて、それぞれどの値をとるのか"⟩

/-- どの操作が、どの状態と引数で受理されるのか（期待される振る舞いのガード） -/
def Behavior.Reader.Question.guard : Topic := ⟨"どの操作が、どの状態と引数で受理されるのか"⟩

/-- どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか（期待される振る舞いの、受理と試せる拒否の組と期待値） -/
def Behavior.Reader.Question.expected : Topic := ⟨"どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか"⟩

/-- 因子と水準。状態や引数を形づくる因子ごとに表を一つ置き、その因子がとる水準を並べる。 -/
def Behavior.Move.factors : Move where
  name := "因子と水準"
  answers t := t = Behavior.Reader.Question.factors
  style s := s.format.Tabular ∧ s.format.TablePerItem

/-- ガード。操作ごとに、受理条件と、外から試せない組の理由を、表で示す。 -/
def Behavior.Move.guard : Move where
  name := "ガード"
  answers t := t = Behavior.Reader.Question.guard
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- 期待値。操作ごとに表を一つ置き、受理と試せる拒否の組ごとに、期待値（受理・拒否とその後の状態）を並べる。 -/
def Behavior.Move.expected : Move where
  name := "期待値"
  answers t := t = Behavior.Reader.Question.expected
  style s := s.format.Tabular ∧ s.format.TablePerItem ∧ s.diction.Concrete

/-- 期待される振る舞いのドキュメントの種類。因子と水準、ガード、期待値、要件の順に置く。節をまたいで同じ語を使い、言い直さない。 -/
def Behavior.genre : Genre :=
  ⟨[Behavior.Move.factors, Behavior.Move.guard, Behavior.Move.expected, Requirement.Move.requirements], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。期待値だけの期待される振る舞いのドキュメントは、種類に従わない（因子と水準を省けない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["期待値"]) :
    ¬(⟨Behavior.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Behavior.genre, h]; decide

/-- 検算。ガードを省いた期待される振る舞いのドキュメントは、種類に従わない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["因子と水準", "期待値"]) :
    ¬(⟨Behavior.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Behavior.genre, h]; decide

end Knowledge.Development
