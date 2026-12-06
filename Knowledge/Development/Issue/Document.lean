import Knowledge.Development.Issue.Model
import Knowledge.Development.PullRequest.Genre

/-! # Issue の文書

Issue の本文を、読者の役割と文書の種類として定める。文書の知識（Documentation）を、開発の Issue に当てはめる。
leaf の Issue は、PR が応える作業の単位で、実装する人と PR の承認者が読む。
読者の役割と文書の種類は、leaf の Issue か親 Issue か（`Issue.Leaf`）で場合分けする。PR が、いつもの PR・親の PR・破棄の PR で
場合分けする（`AnyPullRequest.genre`）のと並ぶ。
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

/-- 何が先に取り込まれていなければならないか（前提とする要件 `Issue.prerequisites`）。実装する人が、いつ始められるかを知る拠り所。
親 Issue の子の順番の、辺の理由にもなる。 -/
def Issue.Leaf.Reader.Question.prerequisites : Topic := ⟨"何が先に取り込まれていなければならないか"⟩

/-- 実装する人の目的。何を作れば終わりかを知り、PR を作る。前提とする要件があれば、何が先に取り込まれていなければならないかの
問いが加わるので、Issue に依存する（PR の承認者の目的が、逸脱があれば理由の問いが加わるので、PR に依存するのと並ぶ）。 -/
def Issue.Leaf.Reader.implementerPurpose (i : Issue) : Purpose where
  needs t := t = Issue.Leaf.Reader.Question.summary ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.rules ∨ t = Issue.Leaf.Reader.Question.why ∨
    (i.prerequisites ≠ [] ∧ t = Issue.Leaf.Reader.Question.prerequisites)

/-- 承認者の目的。PR が応える Issue の要件一つずつと、満たしたかの判断の基準と、要求の価値を知る。 -/
def Issue.Leaf.Reader.approverPurpose : Purpose where
  needs t := t = PullRequest.Approver.Question.requested ∨ t = Issue.Leaf.Reader.Question.done ∨
    t = Issue.Leaf.Reader.Question.why

/-- leaf の Issue の読者の役割。実装する人と、PR の承認者の目的を持つ。 -/
def Issue.leafReader (i : Issue) : Role :=
  ⟨[Issue.Leaf.Reader.implementerPurpose i, Issue.Leaf.Reader.approverPurpose], by simp⟩

/-- 検算。要件一つずつ（PR の承認者の問い）は、leaf の Issue の読者が必要とする。 -/
example (i : Issue) : ∃ g ∈ (Issue.leafReader i).purposes, g.needs PullRequest.Approver.Question.requested :=
  ⟨Issue.Leaf.Reader.approverPurpose, by simp [Issue.leafReader], Or.inl rfl⟩

/-! ## leaf の Issue の働き -/

/-- なぜ。困りごと（今どうなっていて、何が問題か）と、変更要件を満たせば困りごとがどう解消するかを、具体的に示す。 -/
def Issue.Leaf.Move.why : Move where
  name := "なぜこの変更を求めるか"
  answers t := t = Issue.Leaf.Reader.Question.why
  style s := s.diction.Concrete

/-- 前提。前提とする要件を、それを提案する Issue の番号と、何が取り込まれていればよいかの組で、箇条書きで示す。
前提がない Issue もあるので、省いてよい。 -/
def Issue.Leaf.Move.prerequisites : Move where
  name := "前提"
  answers t := t = Issue.Leaf.Reader.Question.prerequisites
  style s := s.format.Bulleted
  optional := true

/-- 変更要件。一文の要約に続けて、要件を一つずつ、満たされたかを判断できる形で、箇条書きで示す。
どの設計ルールに従い、どれを変えるかも、ここで示す。具体的に書く。 -/
def Issue.Leaf.Move.change : Move where
  name := "変更要件"
  answers t := t = Issue.Leaf.Reader.Question.summary ∨ t = PullRequest.Approver.Question.requested ∨
    t = Issue.Leaf.Reader.Question.done ∨ t = Issue.Leaf.Reader.Question.rules
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-- 範囲の外。この Issue で扱わないことを示し、どうなれば満たしたと言えるかの境界を引く。ないこともあるので、省いてよい。 -/
def Issue.Leaf.Move.outOfScope : Move where
  name := "範囲の外"
  answers t := t = Issue.Leaf.Reader.Question.done
  style s := s.diction.Concrete
  optional := true

/-! ## leaf の Issue の種類 -/

/-- leaf の Issue の文書の種類。なぜ・前提・変更要件・範囲の外の順に並べる。前提と範囲の外は、省いてよい。
前提を変更要件より前に置くのは、実装する人が、始められるかを先に知るため。
前提と範囲の外は、変更要件の節の中の段落でなく、節として持つ。見出しで見つけられ、どの働きの節かが見出しから分かるため。
Issue と PR で同じ語を使い、言い直さない。Issue を番号で参照する節は、PR の文書と同じく箇条書きにする（`PullRequest.ReferencesByNumber`）。
種類に従うことは、規則の強さの程度の段にある。従わなくても受け入れの条件は破らず、読む費用（`Reader.genreCost`）が増える。
種類の style に置く規則も、同じく程度の段で、外れると読む費用が増える。 -/
def Issue.leafGenre : Genre where
  moves := [Issue.Leaf.Move.why, Issue.Leaf.Move.prerequisites, Issue.Leaf.Move.change, Issue.Leaf.Move.outOfScope]
  style ss := Diction.NoRephrasing (ss.map (·.diction)) ∧
    ∀ s ∈ ss, PullRequest.ReferencesByNumber s.diction → s.format.Bulleted

/-- leaf の Issue の文書 -/
def Issue.leafDocument (sections : List Section) : Document :=
  ⟨Issue.leafGenre, sections⟩

/-- 検算。前提も範囲の外もなければ、なぜと変更要件だけでよい。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件"]) :
    (Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 検算。前提は、変更要件より前に置く。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件", "前提"]) :
    ¬(Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 検算。変更要件の節は省けない（なぜだけの Issue は、詰め終わっていない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "前提"]) :
    ¬(Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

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

/-! ## Issue の文書の場合分け

読者の役割と文書の種類を、leaf の Issue か親 Issue か（`Issue.Leaf`）で場合分けする。 -/

open Classical in
/-- Issue の読者の役割。leaf の Issue なら実装する人と承認者、親 Issue なら子に取りかかり進み具合を見る人。 -/
noncomputable def Issue.reader (i : Issue) : Role :=
  if i.Leaf then Issue.leafReader i else Issue.parentReader

open Classical in
/-- Issue の文書の種類。leaf の Issue なら `Issue.leafGenre`、親 Issue なら `Issue.parentGenre`。 -/
noncomputable def Issue.genre (i : Issue) : Genre :=
  if i.Leaf then Issue.leafGenre else Issue.parentGenre

/-- Issue の文書。Issue で決まる種類の文書として出し、節の並びだけを決める。 -/
noncomputable def Issue.document (i : Issue) (sections : List Section) : Document :=
  ⟨i.genre, sections⟩

/-- leaf の Issue の読者は、実装する人と承認者。 -/
theorem Issue.reader_of_leaf {i : Issue} (h : i.Leaf) : i.reader = Issue.leafReader i := by
  simp [Issue.reader, h]

/-- 親 Issue の読者は、親 Issue の読者の役割。 -/
theorem Issue.reader_of_not_leaf {i : Issue} (h : ¬i.Leaf) : i.reader = Issue.parentReader := by
  simp [Issue.reader, h]

/-- leaf の Issue の文書は、leaf の Issue の文書の種類の文書。 -/
theorem Issue.document_of_leaf {i : Issue} (h : i.Leaf) (ss : List Section) :
    i.document ss = Issue.leafDocument ss := by
  simp [Issue.document, Issue.genre, Issue.leafDocument, h]

/-- 親 Issue の文書は、親 Issue の文書の種類の文書。 -/
theorem Issue.document_of_not_leaf {i : Issue} (h : ¬i.Leaf) (ss : List Section) :
    i.document ss = Issue.parentDocument ss := by
  simp [Issue.document, Issue.genre, Issue.parentDocument, h]

end Knowledge.Development
