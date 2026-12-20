import Knowledge.Development.Observation.Model
import Knowledge.Development.Artifact.Correctness
import Knowledge.Development.Task.ChangeRequest

/-! # 検証のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Justification Admits)

/-! ## 証拠

実行者ごとに、CI の自動テスト、AI の実動作、人の実動作を区別する。どの手段も、実装を動かして仕様と照らす。
CI の自動テストが照らすのはテストコードに書き写した期待値だが、写しが仕様と合うかは手段そのものの正しさの問題で、
照らす相手は仕様のままである。意図や目的と照らすことは妥当性確認の側にあり、検証の手段には含めない。 -/

/-- 実施主体。実装した者と、AI の実動作を確かめる者を区別する。 -/
opaque Agent : Type

/-- CI の自動テストの結果。仕様の期待値をテストコードに書き写し、CI が走らせて照らした実行結果。 -/
opaque AutomatedEvidence : Type

/-- AI の実動作の記録。何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの四つを残す。 -/
structure AIEvidence.Record where
  executed : Option String  -- 何を動かしたか
  observed : Option String  -- 何を観測したか
  specRef : Option String   -- 仕様のどこと照らしたか
  verdict : Option String   -- どう判定したか

/-- 記録が残る。何を動かし、何を観測し、仕様のどこと照らしてどう判定したかがすべてそろっている。 -/
def AIEvidence.Record.Complete (r : AIEvidence.Record) : Prop :=
  r.executed.isSome ∧ r.observed.isSome ∧ r.specRef.isSome ∧ r.verdict.isSome

/-- AI の実動作。AI が実装を動かして仕様と照らした証拠。テストコードに書き写した期待値と照らす CI の自動テストの結果とは別に定める。
AI の実動作の判定の正しさを確かめる方法は範囲の外とする。 -/
structure AIEvidence where
  record : AIEvidence.Record  -- 何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの記録
  executor : Agent            -- 実動作を確かめた者
  implementer : Agent         -- 実装した者

/-- AI の実動作を証拠として使う条件（条件の段）。何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの記録が残り、
実装した者から独立している。理由を書いても外せない。判定の正しさを確かめる方法は範囲の外とする。 -/
def AIEvidence.Usable : AIEvidence → Prop :=
  Accepts fun e => e.record.Complete ∧ e.executor ≠ e.implementer

/-- 人の実動作。人が実装を動かして仕様と照らした証拠。CI の自動テストや AI の実動作と同じく仕様と照らす手段の一つで、
照らす相手は変わらない。 -/
opaque HumanEvidence : Type

/-- 証拠。実行者ごとに、CI の自動テストの結果、AI の実動作、人の実動作を区別する。CI の自動テストには範囲があり、
e2e なら実装の全体を、unit なら部品を動かす。 -/
inductive Evidence where
  | ci (scope : TestDesign.Scope) (e : AutomatedEvidence)  -- CI の自動テストの結果（仕様の期待値をテストコードに書き写して照らす）
  | ai (e : AIEvidence)                                    -- AI の実動作（AI が実装を動かして仕様と照らす）
  | human (e : HumanEvidence)                              -- 人の実動作（人が実装を動かして仕様と照らす）

/-- 証拠に対応する検査手段。AI と人は実装を外から動かすので、範囲は e2e。 -/
def Evidence.method : Evidence → TestDesign.Method
  | .ci s _ => ⟨(s, .ci), fun _ => rfl⟩
  | .ai _ => .e2e .ai
  | .human _ => .e2e .human

/-- 証拠として使える。AI の実動作には、記録が残ることと実装した者からの独立（`AIEvidence.Usable`）を条件とする。 -/
def Evidence.Usable : Evidence → Prop
  | .ci _ _ => True
  | .ai e => e.Usable
  | .human _ => True

/-- 観測された。動作確認によって、その証拠が実際に得られた。 -/
opaque Evidence.Observed : Evidence → Prop

/-- `es.Exercises p` は「実動作の証拠の並び `es` が、命題 `p` を確かめる」。証拠が観測されれば `p` が成り立つと言えるだけの
動作を、その証拠が含む。どの動作確認が何を確かめるかは、人が判定する。 -/
opaque Evidence.Exercises : List Evidence → Proposition → Prop

/-- AI の実動作は、CI の自動テストの結果とは別の証拠である。 -/
theorem Evidence.ai_ne_ci (a : AIEvidence) (s : TestDesign.Scope) (t : AutomatedEvidence) :
    Evidence.ai a ≠ Evidence.ci s t := by
  intro h
  cases h

/-- 記録がそろい、実装した者から独立していれば、AI の実動作を証拠として使える。 -/
theorem AIEvidence.usable_of_complete_independent {e : AIEvidence}
    (hr : e.record.Complete) (hi : e.executor ≠ e.implementer) : e.Usable :=
  ⟨hr, hi⟩

/-- 実装した者と同一の主体による AI の実動作は、証拠として使えない。 -/
theorem AIEvidence.not_usable_of_same_agent {e : AIEvidence} (h : e.executor = e.implementer) :
    ¬e.Usable :=
  fun hu => hu.2 h

/-- 検算。何を動かしたかの記録が欠けた AI の実動作は、証拠として使えない。 -/
example (a b : Agent) :
    ¬(AIEvidence.mk ⟨none, some "終了コード 0", some "validate の json 水準", some "一致"⟩ a b).Usable := by
  intro hu
  simp [AIEvidence.Usable, Accepts, AIEvidence.Record.Complete] at hu

/-- 検算。何を観測したかの記録が欠けた AI の実動作は、証拠として使えない。 -/
example (a b : Agent) :
    ¬(AIEvidence.mk ⟨some "okq validate --format json", none, some "validate の json 水準", some "一致"⟩ a b).Usable := by
  intro hu
  simp [AIEvidence.Usable, Accepts, AIEvidence.Record.Complete] at hu

/-- 検算。仕様のどこと照らしたかの記録が欠けた AI の実動作は、証拠として使えない。 -/
example (a b : Agent) :
    ¬(AIEvidence.mk ⟨some "okq validate --format json", some "終了コード 0", none, some "一致"⟩ a b).Usable := by
  intro hu
  simp [AIEvidence.Usable, Accepts, AIEvidence.Record.Complete] at hu

/-- 検算。どう判定したかの記録が欠けた AI の実動作は、証拠として使えない。 -/
example (a b : Agent) :
    ¬(AIEvidence.mk ⟨some "okq validate --format json", some "終了コード 0", some "validate の json 水準", none⟩ a b).Usable := by
  intro hu
  simp [AIEvidence.Usable, Accepts, AIEvidence.Record.Complete] at hu

/-- 検算。四つの記録がそろい、実装した者から独立していれば、AI の実動作を証拠として使える。 -/
example (a b : Agent) (h : a ≠ b) :
    (AIEvidence.mk ⟨some "okq validate --format json", some "終了コード 0", some "validate の json 水準", some "一致"⟩ a b).Usable := by
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, h⟩

/-! ## 確かめたか -/

/-- 確かめた。証明は動作確認を伴って成立するので、追加の証拠が観測されて使えること（AI の実動作は記録と独立の条件を満たす）、
自動で確かめられた証拠 `automated` と合わせて観測されれば `P` が成り立つという論証がある。
自動で確かめられた証拠は書き写さずに使えるようにする。 -/
def Coverage.Checked (automated : List Evidence) (P : Prop) : Prop :=
  ∃ es : List Evidence, (∀ e ∈ es, e.Observed ∧ e.Usable) ∧  -- 追加の証拠とその観測・使用条件
    ((∀ e ∈ automated ++ es, e.Observed) → P)                 -- 観測されれば成り立つという論証

/-- 確かめたか。確かめたか、確かめない理由を持つ（逸脱の段）。 -/
structure Coverage (automated : List Evidence) (P : Prop) where
  justification : Option Justification                             -- 確かめない理由
  admits : Admits (Coverage.Checked automated P) (justification = some ·)  -- 確かめたか、確かめない理由を持つ

/-- 確かめない部分の理由の一覧 -/
def Coverage.justifications {automated : List Evidence} {α : Type} {P : α → Prop} (l : List α)
    (f : ∀ x ∈ l, Coverage automated (P x)) :
    List Justification :=
  l.attach.filterMap fun ⟨x, h⟩ => (f x h).justification

/-- 手段 `m` で確かめた。CI が実行する項目では、自動で確かめられた証拠 `automated` を書き写さずに使える。
AI や人が実行する項目では、CI の証拠 `automated` に頼らず、その手段の使えて観測された証拠だけで論証する。
unit の項目の論証は、部品の証拠から振る舞いへの論証を含む。 -/
def Coverage.CheckedFor (automated : List Evidence) (m : TestDesign.Method) (P : Prop) : Prop :=
  let base := match m.runner with | .ci => automated | .ai | .human => []
  ∃ es : List Evidence, (∀ e ∈ es, e.method = m ∧ e.Observed ∧ e.Usable) ∧
    ((∀ e ∈ base ++ es, e.Observed) → P)

/-- 手段 `m` で確かめたか。確かめたか、確かめない理由を持つ（逸脱の段）。 -/
structure CoverageFor (automated : List Evidence) (m : TestDesign.Method) (P : Prop) where
  justification : Option Justification                                          -- 確かめない理由
  admits : Admits (Coverage.CheckedFor automated m P) (justification = some ·)  -- 確かめたか、確かめない理由を持つ

/-! ## 組み合わせの一覧

振る舞いの組み合わせを全部並べ、一覧に漏れがないことを示す。 -/

/-- 状態の一覧。因子ごとの水準を掛け合わせて、状態を並べる。状態と引数の組み合わせ（`Behavior.cases`）は、これを掛け合わせて作る。 -/
def Factor.cases : (fs : List Factor) → List (Factor.Case fs)
  | [] => [⟨[], trivial⟩]
  | f :: fs => f.levels.attach.flatMap fun l => (Factor.cases fs).map fun c => ⟨l.1 :: c.1, l.2, c.2⟩

/-- どの状態も、状態の一覧にある。一覧の状態をすべて確かめれば、どの状態も確かめたことになる。 -/
theorem Factor.mem_cases : ∀ (fs : List Factor) (c : Factor.Case fs), c ∈ Factor.cases fs
  | [], ⟨[], _⟩ => List.mem_singleton.mpr rfl
  | [], ⟨_ :: _, h⟩ => h.elim
  | _ :: _, ⟨[], h⟩ => h.elim
  | f :: fs, ⟨l :: ls, ⟨hl, hs⟩⟩ => by
      rw [Factor.cases, List.mem_flatMap]
      exact ⟨⟨l, hl⟩, List.mem_attach _ _, List.mem_map.mpr ⟨⟨ls, hs⟩, Factor.mem_cases fs ⟨ls, hs⟩, rfl⟩⟩

open Classical in
/-- 振る舞いの組み合わせの一覧。状態の組み合わせの一覧と、引数の組み合わせの一覧を掛け合わせ、ガードを満たす組を残す。 -/
noncomputable def Behavior.cases (b : Behavior) : List b.guard.Case :=
  ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x)).filterMap
    fun p => if h : b.guard p.1 p.2 then some ⟨p, h⟩ else none

/-- どの組も、振る舞いの組み合わせの一覧にある。一覧の組をすべて確かめれば、ガードを満たすどの状態と引数の組も確かめたことになる。 -/
theorem Behavior.mem_cases (b : Behavior) (x : b.guard.Case) : x ∈ b.cases := by
  refine List.mem_filterMap.mpr ⟨x.1, List.mem_flatMap.mpr ⟨x.1.1, Factor.mem_cases _ _,
    List.mem_map.mpr ⟨x.1.2, Factor.mem_cases _ _, rfl⟩⟩, ?_⟩
  simp [x.2]

/-! ## 要件の論証

観測できるのは振る舞いであって、要件ではない。要件の葉は形式的に検証できる命題なので、要件の出どころ（振る舞いと制約）から論証で導く。
論証の根拠は、出どころの振る舞いの組と、出どころの制約である。 -/

/-- 出どころが成り立つ。振る舞いなら実装全体が実現し、制約なら成果物で充足されている。 -/
def Requirement.Basis.HoldsIn : Requirement.Basis → Artifact → Prop
  | .behavior b, a => b.RealizedBy a.code
  | .constraint c, a => c.FulfilledIn a

/-- 出どころから論証できる。成果物 `a` で、要件 `r` の出どころのうち断面にあるもの（`Requirement.Basis.Within`）がどれも成り立てば、`r` が成り立つ。
出どころにない振る舞いや制約にも、断面にない出どころにも頼らないので、論証の根拠は、断面にある出どころの振る舞いの組と制約に限られる。 -/
def Requirement.ArguedFrom (r : Requirement) (a : Artifact) : Prop :=
  (∀ β ∈ r.basis, β.Within a.spec.behaviors a.spec.constraints → β.HoldsIn a) → r.Holds a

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

/-! ## 検証と品質保証の分担 -/

/-- 照合した。実装全体 `impl` で、振る舞い `b` の操作に、組 `x` の状態と引数を渡して動かし、観測した新たな状態が、期待値と同じ。
検証が確かめるのは、ガードを満たす状態と引数の組一つずつの、この一致である。 -/
def Behavior.Matches (b : Behavior) (impl : List Implementation) (x : b.guard.Case) : Prop :=
  Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expected x

/-- ユースケースを照合した。成果物 `a` で、始まりの状態に合う状態から、具体化した列の操作を順に動かして着いた状態が、
ユースケース `u` の期待値に合う。PR の検証の条件からは外し、品質保証の項目として確かめる。 -/
def UseCase.Matches (u : UseCase) (a : Artifact) : Prop :=
  u.RealizedIn a

/-- PR が変えた振る舞い。変更後の仕様にある振る舞いのうち、変更前の仕様にない（追加・変更された）もの、
または実装の変更で観測される結果が変わったもの。 -/
def Artifact.Diff.ChangedBehavior (d : Artifact.Diff) (b : Behavior) : Prop :=
  b ∈ d.after.spec.behaviors ∧
    (b ∉ d.before.spec.behaviors ∨
      ∃ x : b.guard.Case,
        Implementation.observe d.before.code b.name b.factors b.params x.1.1 x.1.2 ≠
          Implementation.observe d.after.code b.name b.factors b.params x.1.1 x.1.2)

/-- 検査項目の手段。ペルソナの試行は、ペルソナ（人）が実装の全体を使って目的を達成できるかを見るので、範囲を e2e、実行者を人に数える。
試行が照らす相手は仕様ではなく目的（妥当性確認の側）だが、証拠の強さと繰り返しの費用は、検証の手段と同じ二つの軸で測れる。 -/
def TestDesign.Item.method {t : TestDesign.Target} : TestDesign.Item t → TestDesign.Method
  | .check _ m _ => m
  | .trial .. => .e2e .human

/-- ペルソナの試行は、人が実行する。 -/
theorem TestDesign.Item.trial_runner {u : UseCase} (p : Persona) (g : Goal) (hs : p = u.subject) (hg : g = u.goal)
    (j : String) : (TestDesign.Item.trial p g hs hg j).method.runner = .human :=
  rfl

/-- 検査設計の項目が成果物 `a` で満たされる。振る舞いは指定した組み合わせごとの照合、
ユースケースの検査項目は畳み込みの照合（品質保証の項目）、制約は充足を問う。
ペルソナの試行は目的を達成できるかを確かめる妥当性確認の側の活動なので、仕様との照合には含めない。 -/
def TestDesign.Item.Matches {t : TestDesign.Target} (item : TestDesign.Item t) (a : Artifact) : Prop :=
  match t, item with
  | .behavior b, .check cases _ _ => ∀ x ∈ cases, b.Matches a.code x
  | .useCase u, .check cases _ _ => ∀ _ ∈ cases, u.Matches a
  | .useCase _, .trial .. => True
  | .constraint c, .check cases _ _ => ∀ _ ∈ cases, c.FulfilledIn a

/-- 組み合わせを指定した検査項目が満たされることは、手段によらない。どの範囲とどの実行者の手段でも、
同じ組み合わせを同じ仕様（振る舞いの期待値・ユースケースの期待値・制約）と照らすため。手段で変わるのは照らす相手ではない。 -/
theorem TestDesign.Item.check_matches_iff_method {t : TestDesign.Target} (cases : List t.Case)
    (m m' : TestDesign.Method) (j j' : String) (a : Artifact) :
    (TestDesign.Item.check cases m j).Matches a ↔ (TestDesign.Item.check cases m' j').Matches a := by
  cases t <;> exact Iff.rfl

/-- PR の検証が確かめる検査項目。変えた振る舞いに対応する検査設計の項目のうち、実行者の繰り返しの費用（`TestDesign.Runner.cost`）が
人より安いもの（CI と AI）。PR の検証は PR ごとに繰り返すので、繰り返しの費用が最も高い人の項目は、照らす相手が同じ仕様でも
PR の検証から外し、リリース前の品質保証で一度まとめて実施する。
ユースケースの畳み込みの照合・ペルソナの試行・制約の項目も、PR の検証から外し、品質保証で実施する。 -/
def TestDesign.Item.ForPullRequest (d : Artifact.Diff) {t : TestDesign.Target} (item : TestDesign.Item t) : Prop :=
  match t, item with
  | .behavior b, .check _ m _ => d.ChangedBehavior b ∧ m.runner.cost < TestDesign.Runner.human.cost
  | .useCase _, _ => False
  | .constraint _, _ => False

/-- PR の検証では扱わず、品質保証で実施する検査項目。振る舞いの項目のうち実行者の繰り返しの費用が人より安くないもの、
ユースケースの項目（畳み込みの照合とペルソナの試行）、制約の項目。 -/
def TestDesign.Item.QualityAssuranceOnly {t : TestDesign.Target} (item : TestDesign.Item t) : Prop :=
  match t, item with
  | .behavior _, .check _ m _ => TestDesign.Runner.human.cost ≤ m.runner.cost
  | .useCase _, _ => True
  | .constraint _, _ => True

/-- ユースケースの項目（畳み込みの照合を含む）は、PR の検証の条件に入らない。 -/
theorem TestDesign.Item.not_forPullRequest_useCase (d : Artifact.Diff) (u : UseCase)
    (item : TestDesign.Item (.useCase u)) : ¬item.ForPullRequest d := by
  cases item <;> simp [TestDesign.Item.ForPullRequest]

/-- ユースケースの項目（畳み込みの照合を含む）は、品質保証の項目である。 -/
theorem TestDesign.Item.qaOnly_useCase (u : UseCase) (item : TestDesign.Item (.useCase u)) :
    item.QualityAssuranceOnly := by
  cases item <;> simp [TestDesign.Item.QualityAssuranceOnly]

/-- ユースケースの畳み込みの照合を受け持つ検査項目が成果物で満たされることと、`UseCase.Matches` は一致する。 -/
theorem TestDesign.Item.useCase_check_matches_iff (u : UseCase) (m : TestDesign.Method) (j : String) (a : Artifact) :
    (TestDesign.Item.check (t := .useCase u) [()] m j).Matches a ↔ u.Matches a :=
  ⟨fun h => h () List.mem_cons_self, fun h _ _ => h⟩

/-- 人が実行する項目は、加えた外から見える振る舞いであっても、PR の検証の条件に入らない。 -/
theorem TestDesign.Item.not_forPullRequest_human (d : Artifact.Diff) (b : Behavior)
    (cases : List b.guard.Case) {m : TestDesign.Method} (hm : m.runner = .human) (j : String) :
    ¬(TestDesign.Item.check (t := .behavior b) cases m j).ForPullRequest d := by
  simp [TestDesign.Item.ForPullRequest, hm]

/-- 人が実行する項目は、品質保証の項目である。 -/
theorem TestDesign.Item.qaOnly_human (b : Behavior) (cases : List b.guard.Case) {m : TestDesign.Method}
    (hm : m.runner = .human) (j : String) :
    (TestDesign.Item.check (t := .behavior b) cases m j).QualityAssuranceOnly := by
  simp [TestDesign.Item.QualityAssuranceOnly, hm]

/-- 変えていない振る舞いの検査項目は、PR の検証の対象にならない。 -/
theorem TestDesign.Item.not_forPullRequest_unchanged {d : Artifact.Diff} {b : Behavior}
    (h : ¬d.ChangedBehavior b) (item : TestDesign.Item (.behavior b)) : ¬item.ForPullRequest d := by
  cases item with
  | check cases m j => simp [TestDesign.Item.ForPullRequest, h]

/-- PR の検証が受け持つ項目と、品質保証だけで実施する項目は重ならない。 -/
theorem TestDesign.Item.forPullRequest_disjoint_qaOnly (d : Artifact.Diff) {t : TestDesign.Target}
    (item : TestDesign.Item t) : item.ForPullRequest d → ¬item.QualityAssuranceOnly := by
  cases t with
  | behavior b =>
    cases item with
    | check cases m j =>
      simp only [TestDesign.Item.ForPullRequest, TestDesign.Item.QualityAssuranceOnly]
      omega
  | useCase u =>
    cases item <;> simp [TestDesign.Item.ForPullRequest]
  | constraint c =>
    cases item <;> simp [TestDesign.Item.ForPullRequest]

/-- 変えた振る舞いの検査項目は、PR の検証（CI と AI が実行する項目）か品質保証のみ（人が実行する項目）のどちらか一方が受け持つ。 -/
theorem TestDesign.Item.forPullRequest_or_qaOnly_of_changed {d : Artifact.Diff} {b : Behavior}
    (h : d.ChangedBehavior b) (item : TestDesign.Item (.behavior b)) :
    item.ForPullRequest d ∨ item.QualityAssuranceOnly := by
  cases item with
  | check cases m j =>
    simp only [TestDesign.Item.ForPullRequest, TestDesign.Item.QualityAssuranceOnly]
    by_cases hr : m.runner.cost < TestDesign.Runner.human.cost
    · exact .inl ⟨h, hr⟩
    · exact .inr (Nat.not_lt.mp hr)

/-- PR の検証が受け持つ項目は、品質保証だけで実施する振る舞いの項目より、実行者の繰り返しの費用が真に安い。 -/
theorem TestDesign.Item.cost_lt_of_forPullRequest {d : Artifact.Diff} {b : Behavior}
    {i i' : TestDesign.Item (.behavior b)} (h : i.ForPullRequest d) (h' : i'.QualityAssuranceOnly) :
    i.method.runner.cost < i'.method.runner.cost := by
  cases i with
  | check _ m _ =>
    cases i' with
    | check _ m' _ =>
      simp only [TestDesign.Item.ForPullRequest, TestDesign.Item.QualityAssuranceOnly, TestDesign.Item.method] at *
      omega

/-! ## PR の検証 -/

/-- PR の検証。差分 `d` が変えた振る舞いに対応する検査設計の項目のうち、PR の検証が受け持つもの（`TestDesign.Item.ForPullRequest`）ごとに、
成果物で満たされることを確かめたか、確かめない理由を持つ（逸脱の段）。
要件は、検証が直接確かめる対象ではなく、出どころの振る舞いと制約から論証したか、示さない理由を持つ。
設計ルールへの適合は、期待と観測の照合ではないので、検証とは別の検査（`ConformanceCheck`）が確かめる。
`automated` は CI で自動に確かめられた証拠で、CI が実行する項目では書き写さずに使える。
AI の実動作の項目は、CI の証拠とは別の証拠として、記録が残り実装した者から独立した AI の実動作で確かめる。 -/
structure Verification (d : Artifact.Diff) (automated : List Evidence) where
  requirements : ∀ r ∈ d.after.spec.requirements, Argued (r.ArguedFrom d.after)  -- 変更後の要件ごと（出どころからの論証）
  items : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items,
    item.ForPullRequest d →
    CoverageFor automated item.method (item.Matches d.after)                     -- 変えた振る舞いに対応する検査設計の項目のうち PR の検証が受け持つものごと

open Classical in
/-- 確かめない検査項目の理由。変えた振る舞いに対応する検査設計の項目のうち、確かめなかったものの理由を並べる。 -/
noncomputable def Verification.itemJustifications {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) : List Justification :=
  d.after.spec.testDesigns.attach.flatMap fun ⟨td, htd⟩ =>
    td.items.attach.filterMap fun ⟨item, hi⟩ =>
      if h : item.ForPullRequest d then (v.items td htd item hi h).justification else none

/-- 確かめない部分の理由。変更後の要件（示さない理由）・変えた振る舞いの検査項目のそれぞれの理由を、この順に並べる。 -/
noncomputable def Verification.uncovered {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) : List Justification :=
  Argued.justifications d.after.spec.requirements v.requirements ++ v.itemJustifications

/-! ## 定理 -/

/-- 確かめない理由がなければ、確かめた。自動で確かめられた証拠が観測されていれば、命題が成り立つ。 -/
theorem Coverage.holds_of_justification_none {automated : List Evidence} {P : Prop} (c : Coverage automated P)
    (hs : ∀ e ∈ automated, e.Observed) (h : c.justification = none) : P := by
  rcases c.admits with ⟨es, o, s⟩ | ⟨j, hj⟩
  · exact s (fun e he => (List.mem_append.mp he).elim (hs e) (fun he' => (o e he').1))
  · rw [h] at hj
    cases hj

/-- 確かめない部分の理由の一覧が空なら、どの部分も確かめた。 -/
theorem Coverage.justification_none_of_justifications_nil {automated : List Evidence} {α : Type} {P : α → Prop}
    {l : List α} {f : ∀ x ∈ l, Coverage automated (P x)} (h : Coverage.justifications l f = [])
    {x : α} (hx : x ∈ l) : (f x hx).justification = none := by
  simp only [Coverage.justifications, List.filterMap_eq_nil_iff] at h
  exact h ⟨x, hx⟩ (List.mem_attach _ _)

/-- 手段 `m` で確かめない理由がなければ、自動で確かめられた証拠が観測されているとき命題が成り立つ。 -/
theorem CoverageFor.holds_of_justification_none {automated : List Evidence} {m : TestDesign.Method} {P : Prop}
    (c : CoverageFor automated m P) (hs : ∀ e ∈ automated, e.Observed) (h : c.justification = none) : P := by
  rcases c.admits with ⟨es, o, s⟩ | ⟨j, hj⟩
  · refine s fun e he => (List.mem_append.mp he).elim (fun hb => ?_) (fun he' => (o e he').2.1)
    revert hb
    split
    · exact hs e
    · simp
    · simp
  · rw [h] at hj
    cases hj

/-- CI 以外（AI と人）が実行する項目は、CI の証拠が観測されたことを前提にせず、確かめない理由がなければ命題が成り立つ。
AI の実動作と人の実動作が、CI の自動テストの結果とは別の証拠であるため。 -/
theorem CoverageFor.holds_of_justification_none_not_ci {automated : List Evidence} {m : TestDesign.Method} {P : Prop}
    (c : CoverageFor automated m P) (hm : m.runner ≠ .ci) (h : c.justification = none) : P := by
  rcases c.admits with ⟨es, o, s⟩ | ⟨j, hj⟩
  · refine s fun e he => (List.mem_append.mp he).elim (fun hb => ?_) (fun he' => (o e he').2.1)
    revert hb
    split
    · contradiction
    · simp
    · simp
  · rw [h] at hj
    cases hj

/-- 確かめない検査項目の理由が空なら、どの PR 検証対象項目にも確かめない理由がない。 -/
theorem Verification.item_justification_none {d : Artifact.Diff} {automated : List Evidence}
    {v : Verification d automated} (h : v.itemJustifications = [])
    {td : TestDesign} (htd : td ∈ d.after.spec.testDesigns)
    {item : TestDesign.Item td.target} (hi : item ∈ td.items) (hf : item.ForPullRequest d) :
    (v.items td htd item hi hf).justification = none := by
  simp only [Verification.itemJustifications, List.flatMap_eq_nil_iff, List.filterMap_eq_nil_iff] at h
  have := h ⟨td, htd⟩ (List.mem_attach _ _) ⟨item, hi⟩ (List.mem_attach _ _)
  simpa [hf] using this

/-- 自動で確かめられた証拠が観測され、確かめない検査項目がなければ、
変えた振る舞いに対応する PR 検証の検査項目はどれも成果物で満たされる。 -/
theorem Verification.items_match {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.itemJustifications = [])
    {td : TestDesign} (htd : td ∈ d.after.spec.testDesigns)
    {item : TestDesign.Item td.target} (hi : item ∈ td.items) (hf : item.ForPullRequest d) :
    item.Matches d.after :=
  (v.items td htd item hi hf).holds_of_justification_none hs
    (v.item_justification_none h htd hi hf)

/-- CI 以外が実行する検査項目は、CI の証拠が観測されたことを前提にせず、確かめない検査項目がなければ成果物で満たされる。
PR の検証の項目からは人が実行する項目が外れる（`TestDesign.Item.ForPullRequest`）ので、ここで当たるのは AI の実動作の項目である。 -/
theorem Verification.items_match_not_ci {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (h : v.itemJustifications = [])
    {td : TestDesign} (htd : td ∈ d.after.spec.testDesigns)
    {item : TestDesign.Item td.target} (hi : item ∈ td.items) (hf : item.ForPullRequest d)
    (hm : item.method.runner ≠ .ci) : item.Matches d.after :=
  (v.items td htd item hi hf).holds_of_justification_none_not_ci hm (v.item_justification_none h htd hi hf)

/-- 検査設計が仕様を覆い省略がなく、自動で確かめられた証拠が観測され、PR の検証に確かめない項目がなく、
品質保証で実施する項目（人が実行する項目）も満たされるなら、変えた振る舞いはどれも実現されている。 -/
theorem Verification.changedBehaviors_realized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.itemJustifications = [])
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    ∀ b ∈ d.after.spec.behaviors, d.ChangedBehavior b → b.RealizedBy d.after.code := by
  intro b hb hch x
  obtain ⟨td, htd, htarget, htdcov⟩ := hcov.behavior hb
  cases td with
  | mk target items omission descent overlap unobservable =>
    simp only at htarget
    subst htarget
    obtain ⟨item, hi, hix⟩ := htdcov.checked x (homit _ htd x)
    cases item with
    | check cases m j =>
      simp only [TestDesign.Item.Covers] at hix
      by_cases hr : m.runner.cost < TestDesign.Runner.human.cost
      · exact v.items_match hs h htd hi ⟨hch, hr⟩ x hix
      · exact hqa _ htd _ hi (Nat.not_lt.mp hr) x hix

/-- 変更前の振る舞いが変更前の実装で実現されており、検査設計が仕様を覆い省略がなく、自動で確かめられた証拠が観測され、
PR の検証に確かめない項目がなく、品質保証で実施する項目も満たされるなら、変更後の振る舞いはどれも実現されている。 -/
theorem Verification.behaviors_realized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.itemJustifications = [])
    (hbase : ∀ b ∈ d.before.spec.behaviors, b.RealizedBy d.before.code)
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    ∀ b ∈ d.after.spec.behaviors, b.RealizedBy d.after.code := by
  intro b hb
  by_cases hch : d.ChangedBehavior b
  · exact v.changedBehaviors_realized hs h hcov homit hqa b hb hch
  · intro x
    have hmem : b ∈ d.before.spec.behaviors :=
      Classical.byContradiction fun hnot => hch ⟨hb, .inl hnot⟩
    have hobs : Implementation.observe d.before.code b.name b.factors b.params x.1.1 x.1.2 =
        Implementation.observe d.after.code b.name b.factors b.params x.1.1 x.1.2 :=
      Classical.byContradiction fun hne => hch ⟨hb, .inr ⟨x, hne⟩⟩
    rw [← hobs]
    exact hbase b hmem x

/-- 検査設計が仕様を覆い省略がなく、品質保証で実施する項目が満たされるなら、制約はどれも充足されている。
制約の項目は品質保証だけで実施するので（`TestDesign.Item.QualityAssuranceOnly`）、PR の検証の結果によらない。 -/
theorem Artifact.Spec.Covered.constraintsFulfilled {a : Artifact} (hcov : a.spec.Covered)
    (homit : ∀ td ∈ a.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ a.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches a) :
    ∀ c ∈ a.spec.constraints, c.FulfilledIn a := by
  intro c hc
  have hm : TestDesign.Target.constraint c ∈ a.spec.targets := by simp [Artifact.Spec.targets, hc]
  obtain ⟨td, htd, he⟩ := List.mem_map.mp (hcov.2.1.mem_iff.mpr hm)
  have htdcov := hcov.2.2 td htd
  cases td with
  | mk target items omission descent overlap unobservable =>
    simp only at he
    subst he
    obtain ⟨item, hi, hix⟩ := htdcov.checked () (homit _ htd ())
    cases item with
    | check cases m j =>
      exact hqa _ htd _ hi (by simp [TestDesign.Item.QualityAssuranceOnly]) () hix

/-- 変更後の振る舞いが実現され、品質保証で実施する項目が満たされ、示さない要件がなければ、変更後の要件はどれも成り立つ。
要件の論証は断面にある出どころの振る舞いと制約に拠るので、振る舞いは検証と品質保証から、制約は品質保証から得る。 -/
theorem Verification.requirements_hold {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (hb : v.itemJustifications = [])
    (hq : Argued.justifications d.after.spec.requirements v.requirements = [])
    (hbase : ∀ b ∈ d.before.spec.behaviors, b.RealizedBy d.before.code)
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    ∀ r ∈ d.after.spec.requirements, r.Holds d.after := by
  intro r hr
  refine (v.requirements r hr).holds_of_justification_none
    (Argued.justification_none_of_justifications_nil hq hr) fun β _ hw => ?_
  cases β with
  | behavior b => exact v.behaviors_realized hs hb hbase hcov homit hqa b hw
  | constraint c => exact hcov.constraintsFulfilled homit hqa c hw

/-- 変更前の振る舞いが実現され、検査設計の網羅・品質保証項目がそろい、自動で確かめられた証拠が観測され、
PR の検証に確かめない部分がなければ、変更後の成果物は正しい。
PR の検証だけでは変えていない振る舞いと品質保証の項目までは保証しないため、リリース前の品質保証と合わせて成果物の正しさを得る。 -/
theorem Verification.realizes_of_uncovered_nil {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.uncovered = [])
    (hbase : ∀ b ∈ d.before.spec.behaviors, b.RealizedBy d.before.code)
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    d.after.Correct := by
  simp only [Verification.uncovered, List.append_eq_nil_iff] at h
  obtain ⟨hq, hb⟩ := h
  exact ⟨v.requirements_hold hs hb hq hbase hcov homit hqa, v.behaviors_realized hs hb hbase hcov homit hqa⟩

/-! ## 検算 -/

/-- 検算。ユースケースの畳み込みの照合が成り立たない断面でも、変えた振る舞いの項目がなく要件の論証があれば PR の検証は通る。
ユースケースの畳み込みの照合は PR の検証の条件から外れ、品質保証の項目になるため。 -/
example (d : Artifact.Diff) (automated : List Evidence) (u : UseCase)
    (_hu : u ∈ d.after.spec.useCases) (_hfail : ¬u.Matches d.after)
    (htd : d.after.spec.testDesigns =
      [TestDesign.mk (.useCase u) [.check [()] (.e2e .ci) "畳み込みの照合"] (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)])
    (hreq : ∀ r ∈ d.after.spec.requirements, r.ArguedFrom d.after) :
    ∃ v : Verification d automated, v.uncovered = [] := by
  refine ⟨⟨fun r hr => ⟨none, .inl (hreq r hr)⟩, fun td htdm item hi hf => ?_⟩, ?_⟩
  · rw [htd] at htdm
    simp only [List.mem_singleton] at htdm
    subst htdm
    exact False.elim (TestDesign.Item.not_forPullRequest_useCase d u item hf)
  · simp only [Verification.uncovered, Verification.itemJustifications, Argued.justifications, List.append_eq_nil_iff]
    refine ⟨by simp, ?_⟩
    rw [List.flatMap_eq_nil_iff]
    intro ⟨td, htdm⟩ _
    rw [List.filterMap_eq_nil_iff]
    intro ⟨item, hi⟩ _
    have htdm' := htdm
    rw [htd] at htdm'
    simp only [List.mem_singleton] at htdm'
    subst htdm'
    simp [TestDesign.Item.not_forPullRequest_useCase]

/-- 検算。加えた外から見える振る舞いの検査設計が CI と人の項目に分かれるとき、PR の検証は CI の項目だけを確かめ、
人の項目は品質保証へ移る。 -/
example (d : Artifact.Diff) (automated : List Evidence) (b : Behavior)
    (_hch : d.ChangedBehavior b) (_hexp : b.Exposed)
    (xs ys : List b.guard.Case)
    (hauto : (∀ e ∈ automated, e.Observed) → ∀ x ∈ xs, b.Matches d.after.code x)
    (htd : d.after.spec.testDesigns =
      [TestDesign.mk (.behavior b)
        [.check xs (.e2e .ci) "CLI を起動して水準を網羅", .check ys (.e2e .human) "人が出力を受け取って仕様と照らす"]
        (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)])
    (hreq : ∀ r ∈ d.after.spec.requirements, r.ArguedFrom d.after) :
    ∃ v : Verification d automated, v.uncovered = [] := by
  refine ⟨⟨fun r hr => ⟨none, .inl (hreq r hr)⟩, fun td htdm item hi hf => ⟨none, .inl ?_⟩⟩, ?_⟩
  · rw [htd] at htdm
    simp only [List.mem_singleton] at htdm
    subst htdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨[], by simp, fun ho => hauto (by simpa [TestDesign.Item.method, TestDesign.Method.e2e,
        TestDesign.Method.runner] using ho)⟩
    · exact False.elim (TestDesign.Item.not_forPullRequest_human d b ys rfl _ hf)
  · simp only [Verification.uncovered, Verification.itemJustifications, Argued.justifications, List.append_eq_nil_iff]
    refine ⟨by simp, ?_⟩
    rw [List.flatMap_eq_nil_iff]
    intro ⟨td, htdm⟩ _
    rw [List.filterMap_eq_nil_iff]
    intro ⟨item, hi⟩ _
    by_cases hf : item.ForPullRequest d <;> simp [hf]

end Knowledge.Development
