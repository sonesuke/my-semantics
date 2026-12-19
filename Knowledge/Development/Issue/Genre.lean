import Knowledge.Development.Issue.Reader

/-! # Issue の文書の種類

Issue の本文を、読者の問いに答える働きと、その並び（文書の種類）として定める。読者の役割と問いは `Reader.lean` に置く。文書の知識（Documentation）を、開発の Issue に当てはめる。
品質保証以外の leaf の Issue は、PR が応える作業の単位で、実装する人と PR の承認者が読む。
品質保証の文書は子の有無によらず実施を伝える。ほかの文書の種類は、leaf の Issue か親 Issue か（`Issue.Leaf`）で場合分けする。PR が、いつもの PR・親の PR・破棄の PR で
場合分けする（`AnyPullRequest.genre`）のと並ぶ。
親は、要件の分け方と段取りを持つ。段取りは子の前提から導けるが、読者が導き直さなくても分かるように示す。
ただし、状態（済んだか・Blocked か）は書かない。状態はリポジトリから導けるので、書くと二か所に書くことになり、どちらかが古くなる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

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

/-- 作業領域。Issue が表す Task で触れてよい作業領域（`Issue.workArea`）を、箇条書きで具体的に示す。Task はいつも作業領域を持つので、省けない。 -/
def Issue.Leaf.Move.workArea : Move where
  name := "作業領域"
  answers t := t = Issue.Leaf.Reader.Question.workArea
  style s := s.diction.Concrete ∧ s.format.Bulleted

/-! ## leaf の Issue の種類 -/

/-- leaf の Issue の文書の種類。なぜ・前提・変更要件・範囲の外・作業領域の順に並べる。前提と範囲の外は、省いてよい。作業領域は省けない。
作業領域を範囲の外の後に置くのは、どちらも変更要件の周りの境界で、範囲の外が扱わない要件を、作業領域が触れてよい場所を引くため。
前提を変更要件より前に置くのは、実装する人が、始められるかを先に知るため。
前提と範囲の外は、変更要件の節の中の段落でなく、節として持つ。見出しで見つけられ、どの働きの節かが見出しから分かるため。
Issue と PR で同じ語を使い、言い直さない。Issue を番号で参照する節は、PR の文書と同じく、番号の中身が見えるように書く（`PullRequest.NumbersShown`）。
種類に従うことは、規則の強さの程度の段にある。従わなくても受け入れの条件は破らず、読む費用（`Reader.genreCost`）が増える。
種類の style に置く規則も、同じく程度の段で、外れると読む費用が増える。 -/
def Issue.leafGenre : Genre where
  moves := [Issue.Leaf.Move.why, Issue.Leaf.Move.prerequisites, Issue.Leaf.Move.change, Issue.Leaf.Move.outOfScope,
    Issue.Leaf.Move.workArea]
  style ss := Diction.NoRephrasing (ss.map (·.diction)) ∧
    ∀ s ∈ ss, PullRequest.NumbersShown s

/-- leaf の Issue の文書 -/
def Issue.leafDocument (sections : List Section) : Document :=
  ⟨Issue.leafGenre, sections⟩

/-- 検算。前提も範囲の外もなければ、なぜと変更要件と作業領域だけでよい。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件", "作業領域"]) :
    (Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 検算。作業領域の節は省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件"]) :
    ¬(Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 検算。前提は、変更要件より前に置く。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "変更要件", "前提", "作業領域"]) :
    ¬(Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 検算。変更要件の節は省けない（なぜだけの Issue は、詰め終わっていない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["なぜこの変更を求めるか", "前提", "作業領域"]) :
    ¬(Issue.leafDocument ss).Ordered := by
  simp only [Document.Ordered, Issue.leafDocument, Issue.leafGenre, h]; decide

/-- 種類に従う leaf の Issue の文書は、作業領域の節を持つ。作業領域の節がない文書は、種類に従わない。 -/
theorem Issue.leafDocument_zone {ss : List Section} (h : (Issue.leafDocument ss).Conforms) :
    Issue.Leaf.Move.workArea.name ∈ ss.map (·.heading) :=
  h.1.2 Issue.Leaf.Move.workArea (by simp [Issue.leafDocument, Issue.leafGenre]) rfl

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

/-! ## Issue の文書の種類の場合分け -/

/-- 断面と範囲。どの版の何を確かめたかを先に示す。 -/
def Issue.QA.Move.scope : Move where
  name := "断面と範囲"
  answers t := t = ⟨"どの断面のどこを確かめたか"⟩
  style s := s.diction.Concrete

/-- 実施の結果。項目と合否を対応させる。 -/
def Issue.QA.Move.results : Move where
  name := "実施の結果"
  answers t := t = ⟨"各項目の結果はどうだったか"⟩
  style s := s.format.Tabular

/-- 前の結果を使ったときだけ、項目と理由を結ぶ。 -/
def Issue.QA.Move.reuse : Move where
  name := "前の断面の結果を使った項目"
  answers t := t = ⟨"どの項目でなぜ前の結果を使ったか"⟩
  style s := s.constructions.Connective
  optional := true

/-- 欠陥があれば、何を直すかを示す。 -/
def Issue.QA.Move.defects : Move where
  name := "見つかった欠陥と振り分け先"
  answers t := t = ⟨"何が見つかりどこを直すか"⟩
  style s := s.diction.Concrete
  optional := true

/-- 品質保証の文書。結果を読んでから、その根拠と修正の依頼をたどる。 -/
def Issue.qaGenre : Genre :=
  ⟨[QA.Move.scope, QA.Move.results, QA.Move.reuse, QA.Move.defects], fun ss =>
    Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。すべて実施し欠陥もなければ二節で足りる。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["断面と範囲", "実施の結果"]) :
    (Document.mk Issue.qaGenre ss).Ordered := by
  simp only [Document.Ordered, Issue.qaGenre, h]; decide

/-- 検算。結果を省けない。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["断面と範囲"]) :
    ¬(Document.mk Issue.qaGenre ss).Ordered := by
  simp only [Document.Ordered, Issue.qaGenre, h]; decide

/-- 検算。任意の二節も順番は入れ替えられない。 -/
example (ss : List Section) (h : ss.map (·.heading) =
    ["断面と範囲", "実施の結果", "見つかった欠陥と振り分け先", "前の断面の結果を使った項目"]) :
    ¬(Document.mk Issue.qaGenre ss).Ordered := by
  simp only [Document.Ordered, Issue.qaGenre, h]; decide

open Classical in
/-- 品質保証を先に分ける。修正の子があっても親の PR のための文書にはならない。 -/
noncomputable def Issue.genre (i : Issue) : Genre :=
  if i.task.QualityAssurance then Issue.qaGenre else if i.Leaf then Issue.leafGenre else Issue.parentGenre

/-- Issue の文書。Issue で決まる種類の文書として出し、節の並びだけを決める。 -/
noncomputable def Issue.document (i : Issue) (sections : List Section) : Document :=
  ⟨i.genre, sections⟩

/-- 品質保証の文書の種類は子の有無に依存しない。 -/
theorem Issue.genre_qa {i : Issue} (h : i.task.QualityAssurance) : i.genre = Issue.qaGenre := by
  simp [Issue.genre, h]

/-- 品質保証以外の leaf の Issue の文書は、leaf の Issue の文書の種類の文書。 -/
theorem Issue.document_of_leaf {i : Issue} (h : i.Leaf) (hq : ¬i.task.QualityAssurance) (ss : List Section) :
    i.document ss = Issue.leafDocument ss := by
  simp [Issue.document, Issue.genre, hq, Issue.leafDocument, h]

/-- 品質保証以外の親 Issue の文書は、親 Issue の文書の種類の文書。 -/
theorem Issue.document_of_not_leaf {i : Issue} (h : ¬i.Leaf) (hq : ¬i.task.QualityAssurance) (ss : List Section) :
    i.document ss = Issue.parentDocument ss := by
  simp [Issue.document, Issue.genre, hq, Issue.parentDocument, h]

end Knowledge.Development
