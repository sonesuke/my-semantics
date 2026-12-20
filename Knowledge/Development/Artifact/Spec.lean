import Knowledge.Development.QualityAssurance.Model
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
  testDesigns : List TestDesign   -- 検査設計

/-- 検査設計と対になる仕様の項目。 -/
def Artifact.Spec.targets (s : Artifact.Spec) : List TestDesign.Target :=
  s.behaviors.map .behavior ++ s.useCases.map .useCase ++ s.constraints.map .constraint

/-- 検査設計が仕様を覆う（条件の段）。順番は問わず、対象の重複・不足・余分を許さない。 -/
def Artifact.Spec.Covered : Artifact.Spec → Prop :=
  Accepts fun s => s.targets.Nodup ∧ (s.testDesigns.map TestDesign.target).Perm s.targets ∧
    ∀ d ∈ s.testDesigns, d.Covers

/-- 振る舞いを変えたら、変更後の振る舞いを覆う設計が断面に要る。 -/
theorem Artifact.Spec.Covered.behavior {s : Artifact.Spec} (h : s.Covered)
    {b : Behavior} (hb : b ∈ s.behaviors) :
    ∃ d ∈ s.testDesigns, d.target = .behavior b ∧ d.Covers := by
  have hm : TestDesign.Target.behavior b ∈ s.targets := by simp [targets, hb]
  obtain ⟨d, hd, he⟩ := List.mem_map.mp (h.2.1.mem_iff.mpr hm)
  exact ⟨d, hd, he, h.2.2 d hd⟩

/-! ## 仕様のつながり

項目どうしの関係は、それぞれの項目の側に置く。ここでは、断面のどの項目もそれを満たすことを、条件として問う。 -/

/-- 要件の出どころがある。どの要件も一つ以上の出どころを指し、そのすべてが断面にある（条件の段）。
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

/-- 断面のアクター。ユースケースが語るアクター。アクターは、ユースケースに語られることで断面にあるので、成果物は別に持たない。 -/
def Artifact.Spec.actors (s : Artifact.Spec) : List Actor :=
  s.useCases.flatMap UseCase.actors

/-- 断面のどのユースケースの主体も、断面のアクターのどれかの値である。 -/
theorem Artifact.Spec.subject_mem_actors {s : Artifact.Spec} {u : UseCase} (hu : u ∈ s.useCases) :
    ∃ x ∈ s.actors, u.subject.actor = x :=
  ⟨u.subject.actor, List.mem_flatMap.mpr ⟨u, hu, u.subject_mem_actors⟩, rfl⟩

/-- 断面のユースケースから、主体のアクターと、その目的を断面の中でたどれる。 -/
theorem Artifact.Spec.goal_mem_subject_goals {s : Artifact.Spec} {u : UseCase} (hu : u ∈ s.useCases) :
    ∃ a ∈ s.actors, u.subject.actor = a ∧ u.goal ∈ a.goals := by
  obtain ⟨a, ha, rfl⟩ := s.subject_mem_actors hu
  exact ⟨_, ha, rfl, u.goal_mem⟩

end Knowledge.Development
