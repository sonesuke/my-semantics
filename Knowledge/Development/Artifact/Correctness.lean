import Knowledge.Development.Artifact.Model
import Knowledge.Development.Observation.Model

/-! # 正しさと適合のモデル

成果物が正しいか、設計ルールに適合するか、ユースケースが実現されているか。観測される振る舞いとの照合で決まる。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits)

/-! ## ユースケースの実現 -/

/-- ユースケースが成果物で実現されている。成果物 `a` のシステムの状態で、断面の振る舞いで列を具体化して、実装全体が実現している。 -/
def UseCase.RealizedIn (u : UseCase) (a : Artifact) : Prop :=
  ∀ fs, a.spec.StateOn fs → u.RealizedBy fs a.spec.behaviors a.code

/-! ## 正しさと適合 -/

/-- `p.Holds a` は「葉の命題 `p` が、成果物 `a` で成り立つ」。成果物が要件を持つので、成果物の後に置く。 -/
opaque Proposition.Holds : Proposition → Artifact → Prop

/-- 要件が成り立つ。葉の命題がすべて成り立つ。要件は分けても、成果物の要件の並びも、すべてのかつなので、
どの要件も、葉の命題がすべて成り立つことに帰着する。 -/
def Requirement.Holds (r : Requirement) (a : Artifact) : Prop :=
  ∀ p ∈ r.atoms, p.Holds a

/-- 正しい。どの要件も成果物で成り立ち、どの振る舞いも実装全体（ソースのコード全体）が実現する。 -/
def Artifact.Correct : Artifact → Prop :=
  Accepts fun a =>
    (∀ r ∈ a.spec.requirements, r.Holds a) ∧
      ∀ b ∈ a.spec.behaviors, b.RealizedBy a.code

/-- 適合する。どの設計ルールも、どのソースも（コードもコメントも）、守るか、守らない理由をソースに書いている。
運用ルールは、ソース一つずつが守るものではないので問わない。 -/
def Artifact.Conforms : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.spec.rules, r.kind = .design → ∀ s ∈ a.sources, Admits (r.ConformedBy s) (s.exemption r = some ·)

/-- 制約がルールに落ちていて、成果物が設計ルールに適合し、運用ルールが表現されていれば、どの制約も充足されている。 -/
theorem Artifact.constraintsFulfilled {a : Artifact} (hr : a.spec.ConstraintsRuled) (hc : a.Conforms)
    (ho : a.OperationsExpressed) : ∀ c ∈ a.spec.constraints, c.FulfilledIn a := by
  intro c hcm
  obtain ⟨r, hrm, hd, u, hu, hb⟩ := hr c hcm
  exact ⟨r, hrm, hd, u, hu, hb, fun hk => hc u hu hk, fun hk => ho u hu hk⟩

/-- 正しい成果物で、ユースケースが振る舞いと噛み合えば、どのユースケースも実現されている。
振る舞いの照合を畳み込むと、ユースケースの実現の根拠になる。 -/
theorem Artifact.Correct.useCaseRealized {a : Artifact} (h : a.Correct) (hc : a.spec.UseCasesCoherent) :
    ∀ u ∈ a.spec.useCases, u.RealizedIn a :=
  fun u hu fs hs => UseCase.realizedBy_of_behaviors (hc fs hs u hu) h.2

end Knowledge.Development
