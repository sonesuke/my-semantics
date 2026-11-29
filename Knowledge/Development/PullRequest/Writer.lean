import Knowledge.Development.PullRequest.Genre
import Knowledge.Documentation.Writer.Model

/-! # PRの書き手

PRの文書の書き手の側。承認者が読まなければならない部分を、内容として述べる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- `p.States x q` は「事柄 `q` が、PR `p` の部分 `x` を述べる」。どう書くかとは独立に決まる。
一つの部分を複数の事柄で述べてもよい。 -/
opaque PullRequest.States : PullRequest → PullRequest.Approver.Part → Point → Prop

/-- 内容がPRを表す。伝えるべき部分のそれぞれを述べる事柄を含み、どの部分も述べない事柄を含まない。
事柄の話題は、それが述べる部分の話題である。内容を書き手が選ぶのでなく、PRから決まるようにし、
逸脱の理由を書かずに済ませられないようにする。内容を節にするのは書き手（意味を保つ、種類に従って書く）の仕事。 -/
structure PullRequest.Describes (c : CognitiveCost) (p : PullRequest) (content : Content) : Prop where
  complete : ∀ x ∈ PullRequest.Approver.parts c p, ∃ q ∈ content.points,
    p.States x q ∧ q.topic = x.topic                             -- 部分ごとに、述べる事柄がある
  sound : ∀ q ∈ content.points, ∃ x ∈ PullRequest.Approver.parts c p,
    p.States x q ∧ q.topic = x.topic                             -- どの事柄も、どれかの部分を述べる

/-- PRの書き手。PRの文書の種類に従い、伝えたいことだけを決める。 -/
def PullRequest.writer (content : Content) : Writer :=
  ⟨content, PullRequest.genre⟩

end Knowledge.Development
