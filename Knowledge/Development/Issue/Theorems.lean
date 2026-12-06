import Knowledge.Development.Issue.Writer

/-! # leaf の Issue の文書についての定理

書き手の側（内容が leaf の Issue を表す）と、読者の側（目的を果たせる）を合わせて言えること。
いつもの PR の文書の定理（`PullRequest.Describes.fulfilled`・`fulfills`）と同じ形で述べる。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-- leaf の Issue の読者が必要とする話題は、どれも、読まなければならない部分の話題である。
実装する人の問い・承認者の問いのそれぞれに、それに答える部分がある。 -/
theorem Issue.Leaf.parts_cover {i : Issue} {g : Purpose} (hg : g ∈ (Issue.leafReader i).purposes) {t : Topic}
    (ht : g.needs t) : ∃ x ∈ Issue.Leaf.parts i, x.topic = t := by
  simp only [Issue.leafReader, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · rcases ht with rfl | rfl | rfl | rfl | ⟨hp, rfl⟩
    · exact ⟨.summary, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.done, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.rules, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.why i.changeRequest.justification, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.prerequisites i.prerequisites, by simp [Issue.Leaf.parts, hp], rfl⟩
  · rcases ht with rfl | rfl | rfl
    · exact ⟨.requested i.atoms, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.done, by simp [Issue.Leaf.parts], rfl⟩
    · exact ⟨.why i.changeRequest.justification, by simp [Issue.Leaf.parts], rfl⟩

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
