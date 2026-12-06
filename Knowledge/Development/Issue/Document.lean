import Knowledge.Development.Issue.Model
import Knowledge.Development.PullRequest.Approver

/-! # Issue の文書

Issue の本文を、読者の役割と文書の種類として定める。文書の知識（Documentation）を、開発の Issue に当てはめる。
leaf の Issue は、PR が応える作業の単位で、実装する人と PR の承認者が読む。
親は、要件の分け方と段取りを持つ。段取りは子の前提から導けるが、読者が導き直さなくても分かるように示す。
ただし、状態（済んだか・Blocked か）は書かない。状態はリポジトリから導けるので、書くと二か所に書くことになり、どちらかが古くなる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## leaf の Issue の読者の問い

leaf の Issue の読者は、実装する人（PR の書き手。開発者 `Developer`）と、PR の承認者。
要件一つずつは、PR の承認者の問い（`PullRequest.Approver.Question.requested`）と同じ問いなので、新しい話題を作らず、それを使う。
PR の範囲の表の行は、この問いへの答え（`Issue.atoms`）になる。 -/

/-- 要するに、何を求めているのか（変更要件の一文の要約） -/
def Issue.Leaf.Reader.Question.summary : Topic := ⟨"要するに、何を求めているのか"⟩

/-- どうなれば満たしたと言えるのか。実装する人には終わりの基準、承認者には判断の基準になる。 -/
def Issue.Leaf.Reader.Question.done : Topic := ⟨"どうなれば満たしたと言えるのか"⟩

/-- どの設計ルールに従い、どれを変えるのか（変更要件の設計ルールの変え方 `Artifact.ChangeRequest.rules`） -/
def Issue.Leaf.Reader.Question.rules : Topic := ⟨"どの設計ルールに従い、どれを変えるのか"⟩

/-- なぜ求めるのか（変更要件の理由 `Artifact.ChangeRequest.justification`）。実装する人が範囲を変えるかを判断する拠り所であり、
承認者が要求の価値を判断する拠り所でもある。 -/
def Issue.Leaf.Reader.Question.why : Topic := ⟨"なぜ求めるのか"⟩

/-- 実装する人の目的。何を作れば終わりかを知り、PR を作る。 -/
def Issue.Leaf.Reader.implementerPurpose : Purpose where
  needs t := t = Issue.Leaf.Reader.Question.summary ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.rules ∨ t = Issue.Leaf.Reader.Question.why

/-- 承認者の目的。PR が応える Issue の要件一つずつと、満たしたかの判断の基準と、要求の価値を知る。 -/
def Issue.Leaf.Reader.approverPurpose : Purpose where
  needs t := t = PullRequest.Approver.Question.requested ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.why

/-- leaf の Issue の読者の役割。実装する人と、PR の承認者の目的を持つ。 -/
def Issue.leafReader : Role :=
  ⟨[Issue.Leaf.Reader.implementerPurpose, Issue.Leaf.Reader.approverPurpose], by simp⟩

/-- 検算。要件一つずつ（PR の承認者の問い）は、leaf の Issue の読者が必要とする。 -/
example : ∃ g ∈ Issue.leafReader.purposes, g.needs PullRequest.Approver.Question.requested :=
  ⟨Issue.Leaf.Reader.approverPurpose, by simp [Issue.leafReader], Or.inl rfl⟩

/-! ## 親 Issue の読者の問い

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
