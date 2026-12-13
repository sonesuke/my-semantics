import Knowledge.Development.PullRequest.Genre
import Knowledge.Documentation.Model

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
structure PullRequest.Describes (c : Developer) (p : PullRequest) (content : Content) : Prop where
  complete : ∀ x ∈ PullRequest.Approver.parts c p, ∃ q ∈ content.points,
    p.States x q ∧ q.topic = x.topic                             -- 部分ごとに、述べる事柄がある
  sound : ∀ q ∈ content.points, ∃ x ∈ PullRequest.Approver.parts c p,
    p.States x q ∧ q.topic = x.topic                             -- どの事柄も、どれかの部分を述べる

/-- PRの書き手。PRの文書の種類に従い、伝えたいことだけを決める。 -/
def PullRequest.writer (content : Content) : Writer :=
  ⟨content, PullRequest.genre⟩

/-! ## 書き手が PR を表すと言えること

書き手の側（内容がPRを表す）と、文書・読者の側の性質を合わせて言えること。 -/
/-- 逸脱があるPRを表す内容を、書き手が意味を保ち種類に従って節にした文書には、逸脱の理由の節がある。
種類では省いてよい節が、PRを表すことで必須になる。 -/
theorem PullRequest.Describes.deviation_mem {c : Developer} {p : PullRequest} {content : Content}
    {sections : List Section} (h : p.Describes c content)
    (hf : (PullRequest.writer content).Faithful (PullRequest.document sections))
    (hc : (PullRequest.writer content).Follows (PullRequest.document sections))
    (hd : p.deviations c ≠ []) :
    PullRequest.Move.deviation.name ∈ sections.map (·.heading) := by
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hd
  -- 逸脱の理由は、範囲・確かめない部分・見積もりの超過・ブランチの決まり・写し・作業領域のどれかの理由の部分として、承認者が読む部分にある
  have hx : ∃ x ∈ PullRequest.Approver.parts c p, x.topic = PullRequest.Approver.Question.rescopeReason ∨
      x.topic = PullRequest.Approver.Question.unverifiedReason ∨ x.topic = PullRequest.Approver.Question.overrunReason ∨
      x.topic = PullRequest.Approver.Question.branchDeviationReason ∨ x.topic = PullRequest.Approver.Question.copyReason ∨
      x.topic = PullRequest.Approver.Question.workAreaReason := by
    simp only [PullRequest.deviations, List.mem_append] at hj
    rcases hj with ((((hj | hj) | hj) | hj) | hj) | hj
    · have hs : p.body.scope.justification = some j := by simpa using hj
      exact ⟨.rescopeReason j, by simp [PullRequest.Approver.parts, hs], by simp [PullRequest.Approver.Part.topic]⟩
    · exact ⟨.unverifiedReason j, by simp [PullRequest.Approver.parts, hj], by simp [PullRequest.Approver.Part.topic]⟩
    · by_cases ho : p.OverEstimate c
      · exact ⟨.overrunReason p.body.implementationJustification, by simp [PullRequest.Approver.parts, ho],
          by simp [PullRequest.Approver.Part.topic]⟩
      · simp [ho] at hj
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact ⟨.branchDeviationReason x.1 x.2, by simp [PullRequest.Approver.parts, hx],
        by simp [PullRequest.Approver.Part.topic]⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
      exact ⟨.copyReason x.1 x.2, by simp [PullRequest.Approver.parts, hx],
        by simp [PullRequest.Approver.Part.topic]⟩
    · have hz : p.body.workAreaJustification = some j := by simpa using hj
      exact ⟨.workAreaReason j, by simp [PullRequest.Approver.parts, hz], by simp [PullRequest.Approver.Part.topic]⟩
  obtain ⟨x, hx, hxt⟩ := hx
  obtain ⟨q, hq, _, htop⟩ := h.complete _ hx
  obtain ⟨s, hs, hqs⟩ := hf.1 q hq
  obtain ⟨m, ⟨hm, hname⟩, hp⟩ := hc.2.2.2.2 s hs q hqs
  rw [htop] at hp
  simp only [PullRequest.document, PullRequest.genre, List.mem_cons, List.not_mem_nil, or_false] at hm
  refine List.mem_map.mpr ⟨s, hs, ?_⟩
  rw [← hname]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl |
    rcases hxt with hxt | hxt | hxt | hxt | hxt | hxt <;> rw [hxt] at hp <;>
    simp [PullRequest.Move.summary, PullRequest.Move.decision, PullRequest.Move.scope,
      PullRequest.Move.change, PullRequest.Move.verification,
      PullRequest.Approver.Question.summary, PullRequest.Approver.Question.approval,
      PullRequest.Approver.Question.requested, PullRequest.Approver.Question.covered,
      PullRequest.Approver.Question.uncovered, PullRequest.Approver.Question.added,
      PullRequest.Approver.Question.change,
      PullRequest.Approver.Question.estimate, PullRequest.Approver.Question.verificationScope,
      PullRequest.Approver.Question.verified, PullRequest.Approver.Question.unverified,
      PullRequest.Approver.Question.rescopeReason, PullRequest.Approver.Question.unverifiedReason,
      PullRequest.Approver.Question.overrunReason, PullRequest.Approver.Question.branchDeviationReason,
      PullRequest.Approver.Question.copyReason, PullRequest.Approver.Question.workAreaReason] at hp

/-- PRを表す内容を理解したモデルは、承認者の目的を果たせる。内容が伝えるべき部分ごとに、その話題に答える事柄を持つので、
それを理解すれば、承認者が必要とする話題を網羅する。 -/
theorem PullRequest.Describes.fulfilled {c : Developer} {p : PullRequest} {content : Content}
    (h : p.Describes c content) {K : MentalModel} (hu : K.Understands (PullRequest.writer content)) :
    (PullRequest.approver c p).Fulfilled K := by
  intro g hg t ht
  simp only [PullRequest.approver, List.mem_cons, List.not_mem_nil, or_false] at hg
  subst hg
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨q, hq, _, htop⟩ := h.complete x hx
  exact ⟨q, hu q hq, htop⟩

/-- PRを表す内容を理解できる承認者は、目的を果たせる。読み終えたモデルが内容を理解していれば、
受け入れの条件の「目的を果たせる」が成り立つ。 -/
theorem PullRequest.Describes.fulfills {c : Developer} {p : PullRequest} {content : Content}
    {sections : List Section} (h : p.Describes c content) {R : Reader} (hr : PullRequest.ReadsAsApprover R c p)
    (hk : ∃ K, R.reads (PullRequest.document sections) K ∧ K.Understands (PullRequest.writer content)) :
    R.Fulfills (PullRequest.writer content) (PullRequest.document sections) := by
  obtain ⟨K, hrd, hu⟩ := hk
  exact ⟨K, hrd, hu, hr.1 ▸ h.fulfilled hu⟩

/-- 逸脱がある PR の文書は、承認の費用に、逸脱の理由の節を読む費用が加わる。
逸脱の理由の節があること（`deviation_mem`）から導く。 -/
theorem PullRequest.Describes.approvalCost_of_deviation {c : Developer} {p : PullRequest} {content : Content}
    {sections : List Section} (h : p.Describes c content)
    (hf : (PullRequest.writer content).Faithful (PullRequest.document sections))
    (hc : (PullRequest.writer content).Follows (PullRequest.document sections))
    (hd : p.deviations c ≠ []) (R : Reader) :
    ∃ s ∈ sections, s.heading = PullRequest.Move.deviation.name ∧
      R.blockCost s ≤ PullRequest.approvalCost R (PullRequest.document sections) := by
  obtain ⟨s, hs, hname⟩ := List.mem_map.mp (h.deviation_mem hf hc hd)
  exact ⟨s, hs, hname, R.blockCost_le_totalCost hs⟩

end Knowledge.Development
