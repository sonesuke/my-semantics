import Knowledge.Development.Issue.Document
import Knowledge.Documentation.Writer.Model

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
  | requested (ps : List Proposition)  -- 要件一つずつ
  | done                               -- どうなれば満たしたと言えるか（要件の並びと、範囲の外）
  | rules                              -- 従う設計ルールと、変える設計ルール（変更要件の設計ルールの変え方）
  | prerequisites (rs : List Requirement)  -- 前提とする要件

/-- 部分の話題。その部分を述べる事柄が答える、読者の問い。 -/
def Issue.Leaf.Part.topic : Issue.Leaf.Part → Topic
  | .summary => Issue.Leaf.Reader.Question.summary
  | .why _ => Issue.Leaf.Reader.Question.why
  | .requested _ => PullRequest.Approver.Question.requested
  | .done => Issue.Leaf.Reader.Question.done
  | .rules => Issue.Leaf.Reader.Question.rules
  | .prerequisites _ => Issue.Leaf.Reader.Question.prerequisites

open Classical in
/-- 読者が読まなければならない部分。前提とする要件は、あるときだけ読む（前提の節は省いてよい）。
要件一つずつの部分は、PR の範囲の表の行になる並び（`Issue.atoms`）を持つ。 -/
noncomputable def Issue.Leaf.parts (i : Issue) : List Issue.Leaf.Part :=
  [.summary, .why i.changeRequest.justification, .requested i.atoms, .done, .rules] ++
    (if i.prerequisites = [] then [] else [.prerequisites i.prerequisites])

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

/-- 前提とする要件がある leaf の Issue を表す内容は、前提を述べる事柄を持つ。前提の節は種類では省いてよいが、
前提があれば、Issue を表すことで述べなければならなくなる。 -/
theorem Issue.Leaf.Describes.prerequisites_mem {i : Issue} {content : Content} (h : Issue.Leaf.Describes i content)
    (hp : i.prerequisites ≠ []) :
    ∃ q ∈ content.points, q.topic = Issue.Leaf.Reader.Question.prerequisites := by
  obtain ⟨q, hq, _, ht⟩ := h.complete (.prerequisites i.prerequisites) (by simp [Issue.Leaf.parts, hp])
  exact ⟨q, hq, ht⟩

end Knowledge.Development
