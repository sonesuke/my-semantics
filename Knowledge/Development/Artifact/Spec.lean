import Knowledge.Discipline.Model
import Knowledge.Development.Requirement.Model
import Knowledge.Development.Behavior.Enrich
import Knowledge.Development.Constraint.Model
import Knowledge.Documentation.Model
import Knowledge.DomainModeling.Model
import Knowledge.Development.Rule.Model

/-! # 仕様のモデル

仕様は、成果物のうち、ファイルでないもの。何があり、どうつながるかを定める。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)

/-- 仕様。成果物のうち、ファイルでないもの。どうあるべきかを言い、どう作ったか（ファイル）とは分ける。
変更の Task は仕様を変え、リファクタリングは仕様を変えない（`PullRequest.Keeps`）。何が作業を変更にするかを
仕様の一か所で決めておくと、仕様に加わったものも、リファクタリングは変えないことになる。
仕様もファイルも断面にあり、変更要件・縛り・前提・作業領域のような作業の側のものは、作業とともに履歴に溶ける。 -/
structure Artifact.Spec where
  requirements : List Requirement  -- 取り込まれた要件
  behaviors : List Behavior        -- 振る舞い
  rules : List Rule                -- ルール
  useCases : List UseCase         -- ユースケース
  constraints : List Constraint    -- 制約

/-! ## 仕様のつながり

項目どうしの関係は、それぞれの項目の側に置く。ここでは、断面のどの項目もそれを満たすことを、条件として問う。 -/

/-- 要件の出どころがある。どの要件も、断面にある振る舞いか制約を一つ以上指す（条件の段）。
要件の理由が、過去の Issue を読まずに断面で分かる。振る舞いから来る要件は、その振る舞いを使うユースケースまでたどれる。 -/
def Artifact.Spec.Derived : Artifact.Spec → Prop :=
  Accepts fun s => ∀ r ∈ s.requirements, r.Grounded s.behaviors s.constraints

/-- ルールの出どころが断面にある（条件の段）。 -/
def Artifact.Spec.RulesGrounded : Artifact.Spec → Prop :=
  Accepts fun s => ∀ u ∈ s.rules, u.Grounded s.requirements

/-- 制約がルールに落ちている。どの制約も、断面の要件を通して、断面のルールに落ちている（条件の段）。 -/
def Artifact.Spec.ConstraintsRuled : Artifact.Spec → Prop :=
  Accepts fun s => ∀ c ∈ s.constraints, c.RuledBy s.requirements s.rules

/-- システムの状態。断面の振る舞いが、因子の並び `fs` の上にある。 -/
def Artifact.Spec.StateOn (s : Artifact.Spec) (fs : List Factor) : Prop :=
  Behavior.SameState s.behaviors fs

/-- 状態が一つ。断面の振る舞いは、どれも同じ因子の並び（システムの状態）の上の操作である（条件の段）。 -/
def Artifact.Spec.OneState : Artifact.Spec → Prop :=
  Accepts fun s => ∃ fs, s.StateOn fs

/-- 因子がユースケースから洗い出されている。システムの状態の因子は、どのユースケースが言及した因子も広げたものである（条件の段）。 -/
def Artifact.Spec.UseCasesEnriched : Artifact.Spec → Prop :=
  Accepts fun s => ∀ fs, s.StateOn fs → ∀ u ∈ s.useCases, Factor.Enriches u.factors fs

/-- ユースケースが振る舞いにある（条件の段）。 -/
def Artifact.Spec.UseCasesBehave : Artifact.Spec → Prop :=
  Accepts fun s => ∀ u ∈ s.useCases, u.Behaves s.behaviors

/-- 振る舞いがユースケースから洗い出されている（条件の段）。振る舞いから来る要件が、誰の何のためにあるかを、
振る舞いを使うユースケースまでたどれる。 -/
def Artifact.Spec.BehaviorsUsed : Artifact.Spec → Prop :=
  Accepts fun s => ∀ b ∈ s.behaviors, b.UsedBy s.useCases

/-- ユースケースが振る舞いと噛み合う。どのユースケースも、システムの状態で、断面の振る舞いと噛み合う（条件の段）。 -/
def Artifact.Spec.UseCasesCoherent : Artifact.Spec → Prop :=
  Accepts fun s => ∀ fs, s.StateOn fs → ∀ u ∈ s.useCases, u.Coherent fs s.behaviors

/-- 断面のユースケースの語。 -/
def Artifact.Spec.useCaseWords (a : Artifact.Spec) : List Documentation.Word :=
  a.useCases.flatMap UseCase.words

/-- 上のコンテキスト `upper` が、断面のユースケースの語でできている。要件を書く、使う人から見た言葉の出どころが、ユースケースであること。 -/
def Artifact.Spec.SpeaksUseCases (a : Artifact.Spec) (upper : DomainModeling.Context) : Prop :=
  ∀ w, w ∈ upper.words ↔ w ∈ a.useCaseWords

/-- 断面のアクター。ユースケースが語るアクター。アクターは、ユースケースに語られることで断面にあるので、成果物は別に持たない。 -/
def Artifact.Spec.actors (s : Artifact.Spec) : List Actor :=
  s.useCases.flatMap UseCase.actors

/-- 断面のどのユースケースの主体も、断面のアクターのどれかの値である。 -/
theorem Artifact.Spec.subject_mem_actors {s : Artifact.Spec} {u : UseCase} (hu : u ∈ s.useCases) :
    ∃ x ∈ s.actors, u.subject.actor = x :=
  ⟨u.subject.actor, List.mem_flatMap.mpr ⟨u, hu, u.subject_mem_actors⟩, rfl⟩

end Knowledge.Development
