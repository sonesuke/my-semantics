import Knowledge.Development.Verification.Model

/-! # 適合の検査のモデル

設計ルールへの適合は、ソースの書き方の決まりに従うかであって、期待される振る舞いと観測される振る舞いの照合ではない。
同じ枠に入れると、検証が何を照合したのかがぼやけるので、検証（`Verification`）とは別の検査として持つ。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

/-- 断面の設計ルール。ルールのうち、設計ルールであるもの。 -/
def Artifact.designRules (a : Artifact) : List Rule :=
  a.spec.rules.filter (·.kind = .design)

/-- 適合の検査。差分 `d` の変更後の設計ルールごとに、どのソースも守るか理由を書いていることを、確かめたか、確かめない理由を持つ（逸脱の段）。
運用ルールは、ソース一つずつの書き方ではないので、ここでは確かめない。
`automated` は CI のように自動で確かめられた証拠（lint など）で、すべてで使える。 -/
structure ConformanceCheck (d : Artifact.Diff) (automated : List Evidence) where
  rules : ∀ r ∈ d.after.designRules, Coverage automated (∀ x ∈ d.after.sources, Admits (r.ConformedBy x) (x.exemption r = some ·))  -- 変更後の設計ルールごと

/-- 確かめない部分の理由。変更後の設計ルールのうち、確かめなかったものの理由を並べる。 -/
def ConformanceCheck.uncovered {d : Artifact.Diff} {automated : List Evidence} (k : ConformanceCheck d automated) :
    List Justification :=
  Coverage.justifications d.after.designRules k.rules

/-- 自動で確かめられた証拠が観測され、確かめない部分がなければ、変更後の成果物は設計ルールに適合する。 -/
theorem ConformanceCheck.conforms_of_uncovered_nil {d : Artifact.Diff} {automated : List Evidence}
    (k : ConformanceCheck d automated) (hs : ∀ e ∈ automated, e.Observed) (h : k.uncovered = []) :
    d.after.Conforms :=
  fun r hr hk i hi =>
    have hd : r ∈ d.after.designRules := List.mem_filter.mpr ⟨hr, by simp [hk]⟩
    (k.rules r hd).holds_of_justification_none hs (Coverage.justification_none_of_justifications_nil h hd) i hi

/-- 変更前の振る舞いが実現され、検査設計の網羅と品質保証の項目がそろい、検証と適合の検査の両方で確かめない部分がなければ、
変更後の成果物は正しく、設計ルールに適合する。 -/
theorem Verification.correct_conforms {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (k : ConformanceCheck d automated) (hs : ∀ e ∈ automated, e.Observed)
    (hv : v.uncovered = []) (hk : k.uncovered = [])
    (hbase : ∀ b ∈ d.before.spec.behaviors, b.RealizedBy d.before.code)
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    d.after.Correct ∧ d.after.Conforms :=
  ⟨v.realizes_of_uncovered_nil hs hv hbase hcov homit hqa, k.conforms_of_uncovered_nil hs hk⟩

end Knowledge.Development
