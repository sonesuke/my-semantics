import Knowledge.Development.Artifact.Model

/-! # 検証のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- 証拠。テストの実行結果や動作確認など。 -/
opaque Evidence : Type

/-- 観測された。動作確認によって、その証拠が実際に得られた。 -/
opaque Evidence.Observed : Evidence → Prop

/-- `es.Exercises p` は「実動作の証拠の並び `es` が、命題 `p` を確かめる」。証拠が観測されれば `p` が成り立つと言えるだけの
動作を、その証拠が含む。どの動作確認が何を確かめるかは、人が判定する。 -/
opaque Evidence.Exercises : List Evidence → Proposition → Prop

/-- 確かめた。証明は動作確認を伴って成立するので、追加の証拠とそれが観測されたこと、
自動で確かめられた証拠 `automated` と合わせて観測されれば `P` が成り立つという論証がある。
自動で確かめられた証拠は書き写さずに使えるようにする。 -/
def Coverage.Checked (automated : List Evidence) (P : Prop) : Prop :=
  ∃ es : List Evidence, (∀ e ∈ es, e.Observed) ∧   -- 追加の証拠とその観測
    ((∀ e ∈ automated ++ es, e.Observed) → P)      -- 観測されれば成り立つという論証

/-- 確かめたか。確かめたか、確かめない理由を持つ（逸脱の段）。 -/
structure Coverage (automated : List Evidence) (P : Prop) where
  justification : Option Justification                             -- 確かめない理由
  admits : Admits (Coverage.Checked automated P) (justification = some ·)  -- 確かめたか、確かめない理由を持つ

/-- 確かめない部分の理由の一覧 -/
def Coverage.justifications {automated : List Evidence} {α : Type} {P : α → Prop} (l : List α)
    (f : ∀ x ∈ l, Coverage automated (P x)) :
    List Justification :=
  l.attach.filterMap fun ⟨x, h⟩ => (f x h).justification

/-! ## 要件の論証

観測できるのは振る舞いであって、要件ではない。要件の葉は形式的に検証できる命題なので、確かめた振る舞いから論証で導く。 -/

/-- 振る舞いから論証できる。成果物 `a` の振る舞いがどれも実装全体で実現されていれば、要件 `r` が成り立つ。 -/
def Requirement.ArguedFrom (r : Requirement) (a : Artifact) : Prop :=
  (∀ b ∈ a.behaviors, b.RealizedBy a.code) → r.Holds a

/-- 論証したか。論証したか、示さない理由を持つ（逸脱の段）。 -/
structure Argued (P : Prop) where
  justification : Option Justification                    -- 示さない理由
  admits : Admits P (justification = some ·)              -- 論証したか、示さない理由を持つ

/-- 示さない部分の理由の一覧 -/
def Argued.justifications {α : Type} {P : α → Prop} (l : List α) (f : ∀ x ∈ l, Argued (P x)) :
    List Justification :=
  l.attach.filterMap fun ⟨x, h⟩ => (f x h).justification

/-- 示さない理由がなければ、論証した。 -/
theorem Argued.holds_of_justification_none {P : Prop} (g : Argued P) (h : g.justification = none) : P := by
  rcases g.admits with hp | ⟨j, hj⟩
  · exact hp
  · rw [h] at hj
    cases hj

/-- 示さない部分の理由の一覧が空なら、どの部分も論証した。 -/
theorem Argued.justification_none_of_justifications_nil {α : Type} {P : α → Prop}
    {l : List α} {f : ∀ x ∈ l, Argued (P x)} (h : Argued.justifications l f = [])
    {x : α} (hx : x ∈ l) : (f x hx).justification = none := by
  simp only [Argued.justifications, List.filterMap_eq_nil_iff] at h
  exact h ⟨x, hx⟩ (List.mem_attach _ _)

/-! ## 検証 -/

/-- 照合した。実装全体 `impl` で、振る舞い `b` の操作を状態 `c` を引数にして動かし、観測した新たな状態が、期待値と同じ。
検証が確かめるのは、引数の状態一つずつの、この一致である。 -/
def Behavior.Matches (b : Behavior) (impl : List Implementation) (c : Factor.Case b.factors) : Prop :=
  Implementation.observe impl b.name b.factors c = b.expected c

/-- ユースケースを照合した。実装全体 `impl` で、始まりの状態から列の操作を順に動かして着いた状態が、ユースケース `u` の期待値と同じ。 -/
def UseCase.Matches (u : UseCase) (impl : List Implementation) : Prop :=
  u.RealizedBy impl

/-- 検証。差分 `d` の変更後の振る舞いの組み合わせごとに、観測が期待値と同じであることを、確かめたか、確かめない理由を持つ（逸脱の段）。
振る舞いは、一回当てた照合（y = f1 x）で確かめても、畳み込んだ照合（y = f1 (f2 x)）で確かめてもよい。
変更後のどのユースケースも、畳み込みの照合で確かめる。確かめない理由を持てない（条件の段）。ユースケースは要求であり、
満たさなければシステムは出荷できない。振る舞いの一部を理由つきで確かめずにおくと、確かめた振る舞いを畳み込んだ道筋が、
確かめていない状態を通ることがあり、振る舞いの照合からは使い方が確かめられないためでもある。
ユースケースの照合の証拠は、その道筋で通った振る舞いの組み合わせの確かめたに使ってよい。
要件は、検証が直接確かめる対象ではなく、確かめた振る舞いから論証したか、示さない理由を持つ。
設計ルールへの適合は、期待と観測の照合ではないので、検証とは別の検査（`ConformanceCheck`）が確かめる。
すべてについて持たせるのは、足りない部分を書かずに済ませられないようにするため。
`automated` はCIのように自動で確かめられた証拠で、すべてで使える。実動作の証拠は組み合わせ一つより大きな単位でよく、
同じ証拠（e2e テストなど）を、いくつもの組み合わせの確かめたで使ってよい。 -/
structure Verification (d : Artifact.Diff) (automated : List Evidence) where
  requirements : ∀ r ∈ d.after.requirements, Argued (r.ArguedFrom d.after)                -- 変更後の要件ごと（振る舞いからの論証）
  behaviors : ∀ b ∈ d.after.behaviors, ∀ c ∈ Factor.cases b.factors,                       -- 変更後の振る舞いの組み合わせごと
    Coverage automated (b.Matches d.after.code c)
  useCases : ∀ u ∈ d.after.useCases, Coverage.Checked automated (u.Matches d.after.code)  -- 変更後のユースケースごと（理由の欄がない）

/-- 確かめない組み合わせの理由。変更後の振る舞いごとに、確かめなかった組み合わせの理由を並べる。 -/
def Verification.behaviorJustifications {d : Artifact.Diff} {automated : List Evidence} (v : Verification d automated) :
    List Justification :=
  d.after.behaviors.attach.flatMap fun ⟨b, hb⟩ => Coverage.justifications (Factor.cases b.factors) (v.behaviors b hb)

/-- 確かめない部分の理由。変更後の要件（示さない理由）・振る舞いの組み合わせのそれぞれの理由を、この順に並べる。 -/
def Verification.uncovered {d : Artifact.Diff} {automated : List Evidence} (v : Verification d automated) :
    List Justification :=
  Argued.justifications d.after.requirements v.requirements ++ v.behaviorJustifications

/-- 確かめない理由がなければ、確かめた。自動で確かめられた証拠が観測されていれば、命題が成り立つ。 -/
theorem Coverage.holds_of_justification_none {automated : List Evidence} {P : Prop} (c : Coverage automated P)
    (hs : ∀ e ∈ automated, e.Observed) (h : c.justification = none) : P := by
  rcases c.admits with ⟨es, o, s⟩ | ⟨j, hj⟩
  · exact s (fun e he => (List.mem_append.mp he).elim (hs e) (o e))
  · rw [h] at hj
    cases hj

/-- 確かめない部分の理由の一覧が空なら、どの部分も確かめた。 -/
theorem Coverage.justification_none_of_justifications_nil {automated : List Evidence} {α : Type} {P : α → Prop}
    {l : List α} {f : ∀ x ∈ l, Coverage automated (P x)} (h : Coverage.justifications l f = [])
    {x : α} (hx : x ∈ l) : (f x hx).justification = none := by
  simp only [Coverage.justifications, List.filterMap_eq_nil_iff] at h
  exact h ⟨x, hx⟩ (List.mem_attach _ _)

/-- 自動で確かめられた証拠が観測され、確かめない組み合わせがなければ、変更後の振る舞いはどれも実現されている。
組み合わせの一覧（`Factor.cases`）に、どの組み合わせもあるため。 -/
theorem Verification.behaviors_realized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.behaviorJustifications = []) :
    ∀ b ∈ d.after.behaviors, b.RealizedBy d.after.code := by
  intro b hb c
  simp only [Verification.behaviorJustifications, List.flatMap_eq_nil_iff] at h
  exact (v.behaviors b hb c (Factor.mem_cases _ c)).holds_of_justification_none hs
    (Coverage.justification_none_of_justifications_nil (h ⟨b, hb⟩ (List.mem_attach _ _)) (Factor.mem_cases _ c))

/-- 自動で確かめられた証拠が観測され、確かめない組み合わせも、示さない要件もなければ、変更後の要件はどれも成り立つ。
要件は、確かめた振る舞いからの論証で成り立つ。 -/
theorem Verification.requirements_hold {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (hb : v.behaviorJustifications = [])
    (hq : Argued.justifications d.after.requirements v.requirements = []) :
    ∀ r ∈ d.after.requirements, r.Holds d.after :=
  fun r hr => (v.requirements r hr).holds_of_justification_none
    (Argued.justification_none_of_justifications_nil hq hr) (v.behaviors_realized hs hb)

/-- 自動で確かめられた証拠が観測され、確かめない部分がなければ、変更後の成果物は正しい。
振る舞いが実現され、要件が成り立つことまで、検証から言える。設計ルールへの適合は、適合の検査（`ConformanceCheck`）から言う。 -/
theorem Verification.realizes_of_uncovered_nil {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.uncovered = []) :
    d.after.Correct := by
  simp only [Verification.uncovered, List.append_eq_nil_iff] at h
  obtain ⟨hq, hb⟩ := h
  exact ⟨v.requirements_hold hs hb hq, v.behaviors_realized hs hb⟩

/-- 自動で確かめられた証拠が観測されていれば、確かめない理由の有無によらず、変更後のどのユースケースも実現されている。
ユースケースは、理由で済ませずに、畳み込みの照合で確かめるため。 -/
theorem Verification.useCases_realized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) :
    ∀ u ∈ d.after.useCases, u.RealizedBy d.after.code := by
  intro u hu
  obtain ⟨es, o, s⟩ := v.useCases u hu
  exact s fun e he => (List.mem_append.mp he).elim (hs e) (o e)

/-- 自動で確かめられた証拠が観測されていれば、確かめない理由の有無によらず、変更後のどの要求のユースケースも実現されている。
要求の実現（`Need.Realized`）は、あとは制約を満たすかだけで決まる。 -/
theorem Verification.needs_useCaseRealized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) :
    ∀ n ∈ d.after.needs, n.UseCaseRealizedIn d.after :=
  fun n hn u hu => v.useCases_realized hs u (List.mem_flatMap.mpr ⟨n, hn, hu⟩)

end Knowledge.Development
