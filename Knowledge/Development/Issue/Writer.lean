import Knowledge.Development.Issue.Genre
import Knowledge.Documentation.Model

/-! # leaf の Issue の書き手

leaf の Issue の文書の書き手（Requestor）の側。leaf の Issue の読者が読まなければならない部分を、内容として述べる。
いつもの PR の書き手（`PullRequest.Describes`）と同じ形で定める。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.Documentation

/-! ## leaf の Issue の部分

読者（実装する人と承認者）が読まなければならない、leaf の Issue の部分。 -/

/-- leaf の Issue の部分。読者が読まなければならないものの単位で、文書で伝える事柄のもとになる。 -/
inductive Issue.Leaf.Part where
  | summary                            -- 一文の要約
  | why (j : Justification)            -- なぜこの変更を求めるか（変更要件の理由）
  | formReason (j : Justification)     -- なぜ Task の既定の形から外れてよいか
  | requested (ps : List Proposition)  -- 要件一つずつ
  | done                               -- どうなれば満たしたと言えるか（要件の並びと、範囲の外）
  | rules                              -- 従う設計ルールと、変える設計ルール（変更要件の設計ルールの変え方）
  | prerequisites (rs : List Requirement) (ws : List Issue)  -- 前提とする要件と、待つリファクタリングの Issue
  | refactoringReason (j : Justification)  -- エントロピーがある作業領域で、先にリファクタリングを置かない理由
  | workArea (z : InformationArchitecture.Map.Zone)  -- 作業領域（触れてよい所）

/-- 部分の話題。その部分を述べる事柄が答える、読者の問い。 -/
def Issue.Leaf.Part.topic : Issue.Leaf.Part → Topic
  | .summary => Issue.Leaf.Reader.Question.summary
  | .why _ | .formReason _ => Issue.Leaf.Reader.Question.why
  | .requested _ => PullRequest.Approver.Question.requested
  | .done => Issue.Leaf.Reader.Question.done
  | .rules => Issue.Leaf.Reader.Question.rules
  | .prerequisites _ _ | .refactoringReason _ => Issue.Leaf.Reader.Question.prerequisites
  | .workArea _ => Issue.Leaf.Reader.Question.workArea

open Classical in
/-- 読者が読まなければならない部分。作業領域は、Task がいつも持つので、いつも読む（作業領域の節は省けない）。前提（前提とする要件と、待つリファクタリング）は、あるときだけ読む（前提の節は省いてよい）。
要件一つずつの部分は、PR の範囲の表の行になる並び（`Issue.atoms`）を持つ。Task の形から外れる理由があれば、なぜの節で伝える。先にリファクタリングを置かない理由があれば、前提の節で伝える。 -/
noncomputable def Issue.Leaf.parts (i : Issue) : List Issue.Leaf.Part :=
  [.summary, .why i.changeRequest.justification, .requested i.atoms, .done, .rules, .workArea i.workArea] ++
    (if i.HasPrerequisites then [.prerequisites i.prerequisites i.waitsFor] else []) ++
    (i.task.formReason.toList.map Issue.Leaf.Part.formReason) ++
    (i.task.refactoringReason.toList.map Issue.Leaf.Part.refactoringReason)

/-! ## 内容が leaf の Issue を表す -/

/-- `i.States x q` は「事柄 `q` が、Issue `i` の部分 `x` を述べる」。どう書くかとは独立に決まる。
一つの部分を複数の事柄で述べてもよい。 -/
opaque Issue.States : Issue → Issue.Leaf.Part → Point → Prop

/-- 内容が leaf の Issue を表す。読まなければならない部分のそれぞれを述べる事柄を含み、どの部分も述べない事柄を含まない。
事柄の話題は、それが述べる部分の話題である。内容を書き手が選ぶのでなく、Issue から決まるようにする。
PR では逸脱が開発者で決まるので開発者を引数に取る（`PullRequest.Describes`）が、Issue の部分は書き手（Requestor）に
依存しないので、引数に取らない。内容を節にするのは書き手（意味を保つ、種類に従って書く）の仕事。 -/
structure Issue.Leaf.Describes (i : Issue) (content : Content) : Prop where
  complete : ∀ x ∈ Issue.Leaf.parts i, ∃ q ∈ content.points,
    i.States x q ∧ q.topic = x.topic                             -- 部分ごとに、述べる事柄がある
  sound : ∀ q ∈ content.points, ∃ x ∈ Issue.Leaf.parts i,
    i.States x q ∧ q.topic = x.topic                             -- どの事柄も、どれかの部分を述べる

/-- leaf の Issue の書き手。leaf の Issue の文書の種類に従い、伝えたいことだけを決める。 -/
def Issue.leafWriter (content : Content) : Writer :=
  ⟨content, Issue.leafGenre⟩

/-- 前提（前提とする要件か、待つリファクタリング）がある leaf の Issue を表す内容は、前提を述べる事柄を持つ。前提の節は種類では省いてよいが、
前提があれば、Issue を表すことで述べなければならなくなる。 -/
theorem Issue.Leaf.Describes.prerequisites_mem {i : Issue} {content : Content} (h : Issue.Leaf.Describes i content)
    (hp : i.HasPrerequisites) :
    ∃ q ∈ content.points, q.topic = Issue.Leaf.Reader.Question.prerequisites := by
  obtain ⟨q, hq, _, ht⟩ := h.complete (.prerequisites i.prerequisites i.waitsFor) (by simp [Issue.Leaf.parts, hp])
  exact ⟨q, hq, ht⟩

/-- leaf の Issue を表す内容は、作業領域を述べる事柄を持つ。前提と違い、作業領域はどの Issue にもあるので、いつも述べなければならない。
実装する人はどこまで整えてよいかを、承認者は作業領域の外に触れたか（`PullRequest.OutOfWorkArea`）を、この事柄から知る。 -/
theorem Issue.Leaf.Describes.zone_mem {i : Issue} {content : Content} (h : Issue.Leaf.Describes i content) :
    ∃ q ∈ content.points, i.States (.workArea i.workArea) q ∧ q.topic = Issue.Leaf.Reader.Question.workArea :=
  h.complete (.workArea i.workArea) (by simp [Issue.Leaf.parts])

/-- Task が形から外れる理由を持てば、その理由を述べる事柄が本文に要る。 -/
theorem Issue.Leaf.Describes.formReason_mem {i : Issue} {content : Content} {j : Justification}
    (h : Issue.Leaf.Describes i content) (hj : i.task.formReason = some j) :
    ∃ q ∈ content.points, i.States (.formReason j) q := by
  obtain ⟨q, hq, hs, _⟩ := h.complete (.formReason j) (by simp [Issue.Leaf.parts, hj])
  exact ⟨q, hq, hs⟩

/-! ## 書き手が leaf の Issue を表すと言えること

書き手の側（内容が leaf の Issue を表す）と、読者の側（目的を果たせる）を合わせて言えること。
いつもの PR の文書の定理（`PullRequest.Describes.fulfilled`・`fulfills`）と同じ形で述べる。 -/
/-- leaf の Issue の読者が必要とする話題は、どれも、読まなければならない部分の話題である。
実装する人の問い・承認者の問いのそれぞれに、それに答える部分がある。 -/
theorem Issue.Leaf.parts_cover {i : Issue} {g : Purpose} (hg : g ∈ (Issue.leafReader i).purposes) {t : Topic}
    (ht : g.needs t) : ∃ x ∈ Issue.Leaf.parts i, x.topic = t := by
  simp only [Issue.leafReader, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rcases ht with rfl | rfl | rfl | rfl | rfl | ⟨hp, rfl⟩
    · exact ⟨.summary, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.done, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.rules, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.why i.changeRequest.justification, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.workArea i.workArea, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.prerequisites i.prerequisites i.waitsFor, by simp [Issue.Leaf.parts, hp], rfl⟩
  · rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨.requested i.atoms, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.done, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.why i.changeRequest.justification, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.workArea i.workArea, by simp [Issue.Leaf.parts], rfl⟩

/-- leaf の Issue を表す内容を理解したモデルは、leaf の Issue の読者の目的を果たせる。内容が読まなければならない部分ごとに、
その話題に答える事柄を持つので、それを理解すれば、実装する人（終わりの基準）と承認者（判断の基準）が必要とする話題を網羅する。 -/
theorem Issue.Leaf.Describes.fulfilled {i : Issue} {content : Content} (h : Issue.Leaf.Describes i content)
    {K : MentalModel} (hu : K.Understands (Issue.leafWriter content)) : (Issue.leafReader i).Fulfilled K := by
  intro g hg t ht
  obtain ⟨x, hx, rfl⟩ := Issue.Leaf.parts_cover hg ht
  obtain ⟨q, hq, _, htop⟩ := h.complete x hx
  exact ⟨q, hu q hq, htop⟩

/-- leaf の Issue を表す内容を理解できる読者は、目的を果たせる。読者の役割が Issue の読者（leaf なので、実装する人と承認者）で、
読み終えたモデルが内容を理解していれば、受け入れの条件の「目的を果たせる」が成り立つ。 -/
theorem Issue.Leaf.Describes.fulfills {i : Issue} {content : Content} {sections : List Section}
    (h : Issue.Leaf.Describes i content) (hl : i.Leaf) {R : Reader} (hr : R.role = i.reader)
    (hk : ∃ K, R.reads (i.document sections) K ∧ K.Understands (Issue.leafWriter content)) :
    R.Fulfills (Issue.leafWriter content) (i.document sections) := by
  obtain ⟨K, hrd, hu⟩ := hk
  rw [Issue.reader_of_leaf hl] at hr
  exact ⟨K, hrd, hu, hr ▸ h.fulfilled hu⟩

end Knowledge.Development
