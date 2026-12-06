import Knowledge.Development.Artifact.Model

/-! # 検証のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

/-- 証拠。テストの実行結果や動作確認など。 -/
opaque Evidence : Type

/-- 観測された。動作確認によって、その証拠が実際に得られた。 -/
opaque Evidence.Observed : Evidence → Prop

/-- 確かめたか。証明は動作確認を伴って成立するので、確かめたなら、追加の証拠とそれが観測されたこと、
自動で確かめられた証拠 `automated` と合わせて観測されれば `P` が成り立つという論証を持つ。
確かめないなら、その理由を持つ。自動で確かめられた証拠は書き写さずに使えるようにする。 -/
inductive Coverage (automated : List Evidence) (P : Prop) where
  | covered (es : List Evidence) (observed : ∀ e ∈ es, e.Observed)  -- 確かめた：追加の証拠とその観測、
      (sufficiency : (∀ e ∈ automated ++ es, e.Observed) → P)      -- 観測されれば成り立つという論証
  | uncovered (j : Justification)                                    -- 確かめない：その理由

/-- 確かめない理由。確かめたなら持たない。 -/
def Coverage.justification {automated : List Evidence} {P : Prop} : Coverage automated P → Option Justification
  | .covered .. => none
  | .uncovered j => some j

/-- 確かめない部分の理由の一覧 -/
def Coverage.justifications {automated : List Evidence} {α : Type} {P : α → Prop} (l : List α)
    (f : ∀ x ∈ l, Coverage automated (P x)) :
    List Justification :=
  l.attach.filterMap fun ⟨x, h⟩ => (f x h).justification

/-- 検証。差分 `d` の変更後の要件・振る舞い・ルールのそれぞれについて、確かめたか、確かめない理由を持つ。
すべてについて持たせるのは、足りない部分を書かずに済ませられないようにするため。
`automated` はCIのように自動で確かめられた証拠で、すべてで使える。実動作の証拠は葉の要件より大きな単位でよく、
同じ証拠（e2e テストなど）を、いくつもの要件の確かめたで使ってよい。そこから要件が成り立つことを示すのが、形式的な論証。 -/
structure Verification (d : Artifact.Diff) (automated : List Evidence) where
  requirements : ∀ r ∈ d.after.requirements, Coverage automated (r.Holds d.after)           -- 変更後の要件ごと
  behaviors : ∀ b ∈ d.after.behaviors, Coverage automated (b.RealizedBy d.after.code)       -- 変更後の振る舞いごと
  rules : ∀ r ∈ d.after.rules, Coverage automated (∀ x ∈ d.after.sources, r.ConformedBy x)  -- 変更後のルールごと

/-- 確かめない部分の理由 -/
def Verification.uncovered {d : Artifact.Diff} {automated : List Evidence} (v : Verification d automated) :
    List Justification :=
  Coverage.justifications d.after.requirements v.requirements ++
    Coverage.justifications d.after.behaviors v.behaviors ++ Coverage.justifications d.after.rules v.rules

/-- 確かめない理由がなければ、確かめた。自動で確かめられた証拠が観測されていれば、命題が成り立つ。 -/
theorem Coverage.holds_of_justification_none {automated : List Evidence} {P : Prop} (c : Coverage automated P)
    (hs : ∀ e ∈ automated, e.Observed) (h : c.justification = none) : P := by
  cases c with
  | covered _ o s => exact s (fun e he => (List.mem_append.mp he).elim (hs e) (o e))
  | uncovered j => simp [Coverage.justification] at h

/-- 確かめない部分の理由の一覧が空なら、どの部分も確かめた。 -/
theorem Coverage.justification_none_of_justifications_nil {automated : List Evidence} {α : Type} {P : α → Prop}
    {l : List α} {f : ∀ x ∈ l, Coverage automated (P x)} (h : Coverage.justifications l f = [])
    {x : α} (hx : x ∈ l) : (f x hx).justification = none := by
  simp only [Coverage.justifications, List.filterMap_eq_nil_iff] at h
  exact h ⟨x, hx⟩ (List.mem_attach _ _)

/-- 自動で確かめられた証拠が観測され、確かめない部分がなければ、変更後の成果物は正しく、ルールに適合する。
要件が成り立つことまで、検証から言える。これが要求の充足の根拠になる。 -/
theorem Verification.realizes_of_uncovered_nil {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.uncovered = []) :
    d.after.Correct ∧ d.after.Conforms := by
  simp only [Verification.uncovered, List.append_eq_nil_iff] at h
  obtain ⟨⟨hq, hb⟩, hr⟩ := h
  refine ⟨⟨fun r hr' => ?_, fun b hb' => ?_⟩, fun r hr' i hi => ?_⟩
  · exact (v.requirements r hr').holds_of_justification_none hs
      (Coverage.justification_none_of_justifications_nil hq hr')
  · exact (v.behaviors b hb').holds_of_justification_none hs
      (Coverage.justification_none_of_justifications_nil hb hb')
  · exact (v.rules r hr').holds_of_justification_none hs
      (Coverage.justification_none_of_justifications_nil hr hr') i hi

end Knowledge.Development
