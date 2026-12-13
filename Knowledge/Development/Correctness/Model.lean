import Knowledge.Development.Artifact.Model
import Knowledge.Development.Observation.Model

/-! # 正しさと適合のモデル

成果物が正しいか、設計ルールに適合するか、要求が実現されているか。観測される振る舞いとの照合で決まる。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts)

/-! ## 要求の実現

要求は、制約を満たす形で目的を実現する。目的はユースケースで実現されるので、実現したかは、
ユースケースの観測される畳み込みとの照合で決まる。 -/

/-- ユースケースが成果物で実現されている。成果物 `a` のシステムの状態で、断面の振る舞いで列を具体化して、実装全体が実現している。 -/
def UseCase.RealizedIn (u : UseCase) (a : Artifact) : Prop :=
  ∀ fs, a.StateOn fs → u.RealizedBy fs a.behaviors a.code

/-- ユースケースが実現されている。要求 `n` のどのユースケースも、成果物 `a` で実現されている。 -/
def Need.UseCaseRealizedIn (n : Need) (a : Artifact) : Prop :=
  ∀ u ∈ n.useCases, u.RealizedIn a

/-- `c.SatisfiedBy a` は「成果物 `a` が、制約 `c` を満たす」。 -/
opaque Constraint.SatisfiedBy : Constraint → Artifact → Prop

/-- 要求が実現されている。断面のすべての制約を満たす形で、ユースケースが実現されている。
制約は、特定の要求に付かず、断面に独立してあり、どの要求を実現するときにもかかる。
制約を破ってユースケースを実現しても、要求は実現されていない。 -/
def Need.Realized (n : Need) (a : Artifact) : Prop :=
  n.UseCaseRealizedIn a ∧ ∀ c ∈ a.constraints, c.SatisfiedBy a

/-- 断面の制約を一つでも破る成果物では、どの要求も実現されていない。制約が、特定の要求でなく、すべての要求にかかるため。 -/
theorem Need.not_realized_of_violates {a : Artifact} {c : Constraint} (hc : c ∈ a.constraints)
    (hv : ¬c.SatisfiedBy a) (n : Need) : ¬n.Realized a :=
  fun h => hv (h.2 c hc)

/-- 要求が実現されていれば、ほかの要求のユースケースが実現されている成果物では、その要求も実現されている。
制約を満たすかは、要求によらず成果物で決まるため。 -/
theorem Need.Realized.of_useCase {a : Artifact} {n m : Need} (h : n.Realized a) (hm : m.UseCaseRealizedIn a) :
    m.Realized a :=
  ⟨hm, h.2⟩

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
    (∀ r ∈ a.requirements, r.Holds a) ∧
      ∀ b ∈ a.behaviors, b.RealizedBy a.code

/-- 適合する。どのソースも（コードもコメントも）、すべての設計ルールに適合する。 -/
def Artifact.Conforms : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.rules, ∀ s ∈ a.sources, r.ConformedBy s

/-- 正しい成果物で、ユースケースが振る舞いと噛み合えば、どの要求のユースケースも実現されている。
振る舞いの照合を畳み込むと、ユースケースの実現、ひいては要求の実現（`Need.Realized`）の根拠になる。 -/
theorem Artifact.Correct.useCaseRealized {a : Artifact} (h : a.Correct) (hc : a.UseCasesCoherent) :
    ∀ n ∈ a.needs, n.UseCaseRealizedIn a :=
  fun n hn u hu fs hs => UseCase.realizedBy_of_behaviors (hc fs hs n hn u hu) h.2

end Knowledge.Development
