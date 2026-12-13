import Knowledge.Development.Behavior.Model
import Knowledge.Documentation.Model

/-! # 期待される振る舞いのドキュメント

仕様のドキュメントの種類のうち、期待される振る舞いのドキュメント。文書の知識（Documentation）を、期待される振る舞いに当てはめる。
因子と水準の働きは、振る舞いを畳み込むユースケースのドキュメントも使う（`Need.genre`）。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- 状態は何でできていて、それぞれどの値をとるのか（期待される振る舞いの因子と水準） -/
def Behavior.Reader.Question.factors : Topic := ⟨"状態は何でできていて、それぞれどの値をとるのか"⟩

/-- どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか（期待される振る舞いの、状態と引数の組と期待値） -/
def Behavior.Reader.Question.expected : Topic := ⟨"どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか"⟩

/-- 因子と水準。状態を形づくる因子と、それぞれがとる水準を、表で示す。 -/
def Behavior.Move.factors : Move where
  name := "因子と水準"
  answers t := t = Behavior.Reader.Question.factors
  style s := s.format.Tabular

/-- 期待値。振る舞い（操作）ごとに、引数の状態と、期待値（意図された新たな状態）を、表で示す。どの状態にも期待値がある。 -/
def Behavior.Move.expected : Move where
  name := "期待値"
  answers t := t = Behavior.Reader.Question.expected
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- 期待される振る舞いのドキュメントの種類。因子と水準のあとに期待値を置く。
Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Behavior.genre : Genre :=
  ⟨[Behavior.Move.factors, Behavior.Move.expected], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。期待値だけの期待される振る舞いのドキュメントは、種類に従わない（因子と水準を省けない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["期待値"]) :
    ¬(⟨Behavior.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Behavior.genre, h]; decide

end Knowledge.Development
