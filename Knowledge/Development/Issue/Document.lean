import Knowledge.Development.Issue.Model
import Knowledge.Documentation.Theorems

/-! # 親 Issue の文書

親 Issue の本文を、読者の役割と文書の種類として定める。文書の知識（Documentation）を、開発の親 Issue に当てはめる。
親は、要件の分け方と段取りを持つ。段取りは子の前提から導けるが、読者が導き直さなくても分かるように示す。
ただし、状態（済んだか・Blocked か）は書かない。状態はリポジトリから導けるので、書くと二か所に書くことになり、どちらかが古くなる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 読者の問い

親 Issue の読者は、次に取りかかる子を選ぶ人と、進み具合を見る人、親の PR の承認者。
「今、どの子を始められるか」も読者の問いだが、それは状態なので、文書は答えない。読者は、子の順番（構造）と、
リポジトリの状態（GitHub の sub-issue の開閉と blocked by）から導く（`Issue.StartableAt`）。 -/

/-- なぜこの親 Issue があるのか（困りごと） -/
def Issue.Reader.Question.why : Topic := ⟨"なぜこの親 Issue があるのか"⟩

/-- 子の Issue は、それぞれ何を引き受けるか（`children`） -/
def Issue.Reader.Question.children : Topic := ⟨"子の Issue は、それぞれ何を引き受けるか"⟩

/-- この分け方で、なぜが解消すると言えるか（`Issue.Covered`） -/
def Issue.Reader.Question.split : Topic := ⟨"この分け方で、なぜが解消すると言えるか"⟩

/-- 何が何を待っているか（`Issue.Precedes`） -/
def Issue.Reader.Question.order : Topic := ⟨"何が何を待っているか"⟩

/-- この親 Issue で扱わないことは何か -/
def Issue.Reader.Question.outOfScope : Topic := ⟨"この親 Issue で扱わないことは何か"⟩

/-- 親 Issue の読者の目的。子に取りかかり、進み具合を見るために、文書が答える問いに答えが要る。 -/
def Issue.Reader.purpose : Purpose where
  needs t := t = Issue.Reader.Question.why ∨ t = Issue.Reader.Question.children ∨
    t = Issue.Reader.Question.split ∨ t = Issue.Reader.Question.order

/-- 親 Issue の読者の役割 -/
def Issue.parentReader : Role :=
  ⟨[Issue.Reader.purpose], by simp⟩

/-! ## 働き -/

/-- 状態を書く。子が済んだか・Blocked かを、本文に書く言葉遣い（チェックリストの [x] など）。 -/
opaque Issue.StatesProgress : Diction → Prop

/-- 図で示す。順番を、GitHub が描く図（Mermaid など）で示す形。 -/
opaque Issue.Diagrammed : Format → Prop

/-- なぜ。困りごと（今どうなっていて、何が問題か）を、具体的に示す。 -/
def Issue.Move.why : Move where
  name := "なぜこの変更を求めるか"
  answers t := t = Issue.Reader.Question.why
  style s := s.diction.Concrete

/-- 子の分け方。子の Issue と、それぞれが引き受ける要件を、箇条書きで示し、合わせると親の要件になることを示す。
子は番号で参照するので、箇条書きにする。状態は書かない。 -/
def Issue.Move.split : Move where
  name := "変更要件"
  answers t := t = Issue.Reader.Question.children ∨ t = Issue.Reader.Question.split
  style s := s.format.Bulleted ∧ s.constructions.Connective ∧ ¬Issue.StatesProgress s.diction

/-- 子の順番。子どうしの「先に済んでいなければならない」を、図で示す。構造だけを示し、状態は書かない。
辺の理由（どの要件が前提か）は、子の本文の「前提」に書くので、ここでは繰り返さない。 -/
def Issue.Move.order : Move where
  name := "子の順番"
  answers t := t = Issue.Reader.Question.order
  style s := Issue.Diagrammed s.format ∧ ¬Issue.StatesProgress s.diction

/-- 範囲の外。この親 Issue で扱わないことを示す。ないこともあるので、省いてよい。 -/
def Issue.Move.outOfScope : Move where
  name := "範囲の外"
  answers t := t = Issue.Reader.Question.outOfScope
  style s := s.diction.Concrete
  optional := true

/-! ## 種類 -/

/-- 親 Issue の文書の種類。なぜ・子の分け方・子の順番の順に並べ、範囲の外は最後に置く（省いてよい）。
どの節にも状態を書かない。 -/
def Issue.parentGenre : Genre where
  moves := [Issue.Move.why, Issue.Move.split, Issue.Move.order, Issue.Move.outOfScope]
  style ss := Diction.NoRephrasing (ss.map (·.diction)) ∧ ∀ s ∈ ss, ¬Issue.StatesProgress s.diction

/-- 親 Issue の文書 -/
def Issue.parentDocument (sections : List Section) : Document :=
  ⟨Issue.parentGenre, sections⟩

/-- 検算。範囲の外がなければ、省いてよい。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件", "子の順番"]) :
    (Issue.parentDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.parentDocument, Issue.parentGenre, h]; decide

/-- 検算。子の順番の節は省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件"]) :
    ¬(Issue.parentDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.parentDocument, Issue.parentGenre, h]; decide

/-- 種類に従う親 Issue の文書は、どの節にも状態を書かない。 -/
theorem Issue.parentDocument_no_progress {ss : List Section} (h : (Issue.parentDocument ss).Conforms) :
    ∀ s ∈ ss, ¬Issue.StatesProgress s.style.diction := fun s hs =>
  h.2.1.2 s.style (List.mem_map.mpr ⟨s, hs, rfl⟩)

end Knowledge.Development
