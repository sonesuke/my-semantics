import Knowledge.Development.Observation.Model
import Knowledge.Development.Artifact.Correctness
import Knowledge.Development.Task.ChangeRequest

/-! # 検証のモデル -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Justification Admits)

/-! ## 証拠と役割

従来の自動テスト（テストコードに書き写した期待値との照合）、AI の実動作（実装を動かして仕様と照らす）、
人による確かめ（意図と照らす）を区別する。 -/

/-- 実施主体。実装した者と、AI の実動作を確かめる者を区別する。 -/
opaque Agent : Type

/-- 従来の自動の証拠。テストコードに書き写した期待値と照らす自動テストの実行結果など。 -/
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

/-- AI の実動作。AI が実装を動かして仕様と照らした証拠。テストコードに書き写した期待値と照らす従来の自動の証拠とは別に定める。
AI の実動作の判定の正しさを確かめる方法は範囲の外とする。 -/
structure AIEvidence where
  record : AIEvidence.Record  -- 何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの記録
  executor : Agent            -- 実動作を確かめた者
  implementer : Agent         -- 実装した者

/-- AI の実動作を証拠として使う条件（条件の段）。何を動かし、何を観測し、仕様のどこと照らしてどう判定したかの記録が残り、
実装した者から独立している。理由を書いても外せない。判定の正しさを確かめる方法は範囲の外とする。 -/
def AIEvidence.Usable : AIEvidence → Prop :=
  Accepts fun e => e.record.Complete ∧ e.executor ≠ e.implementer

/-- 人の実動作。仕様の期待値だけでなく、意図と照らして確かめる役割を持つ。 -/
opaque HumanEvidence : Type

/-- 証拠。従来の自動の証拠、AI の実動作、人の実動作を区別する。 -/
inductive Evidence where
  | automated (e : AutomatedEvidence)  -- 従来の自動の証拠（テストコードに書き写した期待値との照合）
  | ai (e : AIEvidence)                -- AI の実動作（実装を動かして仕様と照らす）
  | human (e : HumanEvidence)          -- 人の実動作（意図と照らす）

/-- 検査手段が照らす役割。従来の自動はテストコードに書き写した期待値、AI の実動作は仕様、人は意図と照らす。 -/
inductive Verification.Role where
  | transcribedExpected  -- テストコードに書き写した期待値と照らす（従来の自動）
  | specification        -- 実装を動かして仕様と照らす（AI の実動作）
  | intent               -- 意図と照らす（人による確かめ）
  deriving DecidableEq

/-- 検査手段の役割。人は、意図と照らす役割を持つ。 -/
def TestDesign.Method.role : TestDesign.Method → Verification.Role
  | .automated => .transcribedExpected
  | .ai => .specification
  | .human => .intent

/-- 証拠に対応する検査手段。 -/
def Evidence.method : Evidence → TestDesign.Method
  | .automated _ => .automated
  | .ai _ => .ai
  | .human _ => .human

/-- 証拠が照らす役割。 -/
def Evidence.role (e : Evidence) : Verification.Role :=
  e.method.role

/-- 証拠として使える。AI の実動作には、記録が残ることと実装した者からの独立（`AIEvidence.Usable`）を条件とする。 -/
def Evidence.Usable : Evidence → Prop
  | .automated _ => True
  | .ai e => e.Usable
  | .human _ => True

/-- 観測された。動作確認によって、その証拠が実際に得られた。 -/
opaque Evidence.Observed : Evidence → Prop

/-- `es.Exercises p` は「実動作の証拠の並び `es` が、命題 `p` を確かめる」。証拠が観測されれば `p` が成り立つと言えるだけの
動作を、その証拠が含む。どの動作確認が何を確かめるかは、人が判定する。 -/
opaque Evidence.Exercises : List Evidence → Proposition → Prop

/-- AI の実動作は、従来の自動の証拠とは別の証拠である。 -/
theorem Evidence.ai_ne_automated (a : AIEvidence) (t : AutomatedEvidence) :
    Evidence.ai a ≠ Evidence.automated t := by
  intro h
  cases h

/-- 人は、意図と照らす役割を持つ。 -/
theorem TestDesign.Method.human_role : TestDesign.Method.human.role = .intent :=
  rfl

/-- 人以外の手段（従来の自動と AI の実動作）は、意図と照らす役割を持たない。 -/
theorem TestDesign.Method.role_ne_intent_of_ne_human {m : TestDesign.Method} (h : m ≠ .human) :
    m.role ≠ .intent := by
  cases m with
  | automated => decide
  | ai => decide
  | human => exact (h rfl).elim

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

/-- 手段 `m` で確かめた。従来の自動の項目（`.automated`）では、自動で確かめられた証拠 `automated` を書き写さずに使える。
AI の実動作（`.ai`）や人の実動作（`.human`）では、従来の自動の証拠 `automated` に頼らず、その手段の使えて観測された証拠だけで論証する。 -/
def Coverage.CheckedFor (automated : List Evidence) (m : TestDesign.Method) (P : Prop) : Prop :=
  let base := match m with | .automated => automated | .ai | .human => []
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

観測できるのは振る舞いであって、要件ではない。要件の葉は形式的に検証できる命題なので、確かめた振る舞いから論証で導く。 -/

/-- 振る舞いから論証できる。成果物 `a` の振る舞いがどれも実装全体で実現されていれば、要件 `r` が成り立つ。 -/
def Requirement.ArguedFrom (r : Requirement) (a : Artifact) : Prop :=
  (∀ b ∈ a.spec.behaviors, b.RealizedBy a.code) → r.Holds a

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

/-- 検査項目の手段。ペルソナの試行は人による確かめと同じく品質保証で実施する。 -/
def TestDesign.Item.method {t : TestDesign.Target} : TestDesign.Item t → TestDesign.Method
  | .check _ m _ => m
  | .trial .. => .human

/-- 検査設計の項目が成果物 `a` で満たされる。振る舞いは指定した組み合わせごとの照合、
ユースケースの検査項目は畳み込みの照合（品質保証の項目）、制約は充足を問う。
ペルソナの試行は目的を達成できるかを確かめる別の活動なので、ここでの照合には含めない。 -/
def TestDesign.Item.Matches {t : TestDesign.Target} (item : TestDesign.Item t) (a : Artifact) : Prop :=
  match t, item with
  | .behavior b, .check cases _ _ => ∀ x ∈ cases, b.Matches a.code x
  | .useCase u, .check cases _ _ => ∀ _ ∈ cases, u.Matches a
  | .useCase _, .trial .. => True
  | .constraint c, .check cases _ _ => ∀ _ ∈ cases, c.FulfilledIn a

/-- PR の検証が確かめる検査項目。変えた振る舞いに対応する検査設計の項目のうち、人による確かめ以外（従来の自動と AI の実動作）。
ユースケースの畳み込みの照合・ペルソナの試行・人による確かめ（加えた外から見える振る舞いを含む）・制約は、
PR の検証から外し、品質保証で実施する。 -/
def TestDesign.Item.ForPullRequest (d : Artifact.Diff) {t : TestDesign.Target} (item : TestDesign.Item t) : Prop :=
  match t, item with
  | .behavior b, .check _ .automated _ => d.ChangedBehavior b
  | .behavior b, .check _ .ai _ => d.ChangedBehavior b
  | .behavior _, .check _ .human _ => False
  | .useCase _, _ => False
  | .constraint _, _ => False

/-- PR の検証では扱わず、品質保証で実施する検査項目。ユースケースの畳み込みの照合、ペルソナの試行、
人による確かめ（意図と照らす役割）、制約の項目。 -/
def TestDesign.Item.QualityAssuranceOnly {t : TestDesign.Target} (item : TestDesign.Item t) : Prop :=
  match t, item with
  | .behavior _, .check _ .human _ => True
  | .useCase _, _ => True
  | .constraint _, _ => True
  | .behavior _, .check _ .automated _ => False
  | .behavior _, .check _ .ai _ => False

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

/-- 人による確かめは、加えた外から見える振る舞いであっても、PR の検証の条件に入らない。 -/
theorem TestDesign.Item.not_forPullRequest_human (d : Artifact.Diff) (b : Behavior)
    (cases : List b.guard.Case) (j : String) :
    ¬(TestDesign.Item.check (t := .behavior b) cases .human j).ForPullRequest d := by
  simp [TestDesign.Item.ForPullRequest]

/-- 人による確かめは、品質保証の項目である。 -/
theorem TestDesign.Item.qaOnly_human (b : Behavior) (cases : List b.guard.Case) (j : String) :
    (TestDesign.Item.check (t := .behavior b) cases .human j).QualityAssuranceOnly :=
  trivial

/-- 変えていない振る舞いの検査項目は、PR の検証の対象にならない。 -/
theorem TestDesign.Item.not_forPullRequest_unchanged {d : Artifact.Diff} {b : Behavior}
    (h : ¬d.ChangedBehavior b) (item : TestDesign.Item (.behavior b)) : ¬item.ForPullRequest d := by
  cases item with
  | check cases m j =>
    cases m <;> simp [TestDesign.Item.ForPullRequest, h]

/-- PR の検証が受け持つ項目と、品質保証だけで実施する項目は重ならない。 -/
theorem TestDesign.Item.forPullRequest_disjoint_qaOnly (d : Artifact.Diff) {t : TestDesign.Target}
    (item : TestDesign.Item t) : item.ForPullRequest d → ¬item.QualityAssuranceOnly := by
  cases t with
  | behavior b =>
    cases item with
    | check cases m j =>
      cases m <;> simp [TestDesign.Item.ForPullRequest, TestDesign.Item.QualityAssuranceOnly]
  | useCase u =>
    cases item <;> simp [TestDesign.Item.ForPullRequest]
  | constraint c =>
    cases item <;> simp [TestDesign.Item.ForPullRequest]

/-- 変えた振る舞いの検査項目は、PR の検証（従来の自動・AI の実動作）か品質保証のみ（人による確かめ）のどちらか一方が受け持つ。 -/
theorem TestDesign.Item.forPullRequest_or_qaOnly_of_changed {d : Artifact.Diff} {b : Behavior}
    (h : d.ChangedBehavior b) (item : TestDesign.Item (.behavior b)) :
    item.ForPullRequest d ∨ item.QualityAssuranceOnly := by
  cases item with
  | check cases m j =>
    cases m
    · exact .inl h
    · exact .inl h
    · exact .inr trivial

/-! ## PR の検証 -/

/-- PR の検証。差分 `d` が変えた振る舞いに対応する検査設計の項目（従来の自動と AI の実動作）ごとに、
成果物で満たされることを確かめたか、確かめない理由を持つ（逸脱の段）。
ユースケースの畳み込みの照合と、加えた外から見える振る舞いの人による確かめは、PR の検証から外し、品質保証へ移す。
要件は、検証が直接確かめる対象ではなく、確かめた振る舞いから論証したか、示さない理由を持つ。
設計ルールへの適合は、期待と観測の照合ではないので、検証とは別の検査（`ConformanceCheck`）が確かめる。
`automated` は CI のように自動で確かめられた従来の自動の証拠で、従来の自動の項目では書き写さずに使える。
AI の実動作の項目は、従来の自動の証拠とは別の証拠として、記録が残り実装した者から独立した AI の実動作で確かめる。 -/
structure Verification (d : Artifact.Diff) (automated : List Evidence) where
  requirements : ∀ r ∈ d.after.spec.requirements, Argued (r.ArguedFrom d.after)  -- 変更後の要件ごと（振る舞いからの論証）
  items : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items,
    item.ForPullRequest d →
    CoverageFor automated item.method (item.Matches d.after)                     -- 変えた振る舞いに対応する検査設計の項目ごと（人による確かめは品質保証へ移す）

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
  · cases m with
    | automated => exact s (fun e he => (List.mem_append.mp he).elim (hs e) (fun he' => (o e he').2.1))
    | ai => exact s (fun e he => by simpa using (o e (by simpa using he)).2.1)
    | human => exact s (fun e he => by simpa using (o e (by simpa using he)).2.1)
  · rw [h] at hj
    cases hj

/-- AI の実動作の項目は、従来の自動の証拠が観測されたことを前提にせず、確かめない理由がなければ命題が成り立つ。
AI の実動作が従来の自動の証拠とは別の証拠であるため。 -/
theorem CoverageFor.holds_of_justification_none_ai {automated : List Evidence} {P : Prop}
    (c : CoverageFor automated .ai P) (h : c.justification = none) : P := by
  rcases c.admits with ⟨es, o, s⟩ | ⟨j, hj⟩
  · exact s (fun e he => (o e (by simpa using he)).2.1)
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

/-- AI の実動作の検査項目は、従来の自動の証拠が観測されたことを前提にせず、
確かめない検査項目がなければ成果物で満たされる。 -/
theorem Verification.ai_items_match {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (h : v.itemJustifications = [])
    {td : TestDesign} (htd : td ∈ d.after.spec.testDesigns)
    {item : TestDesign.Item td.target} (hi : item ∈ td.items) (hf : item.ForPullRequest d)
    (hm : item.method = .ai) : item.Matches d.after := by
  have hn := v.item_justification_none h htd hi hf
  rcases (v.items td htd item hi hf).admits with hc | ⟨j, hj⟩
  · rw [hm] at hc
    obtain ⟨es, o, s⟩ := hc
    exact s fun e he => (o e (by simpa using he)).2.1
  · rw [hn] at hj
    cases hj

/-- 検査設計が仕様を覆い省略がなく、自動で確かめられた証拠が観測され、PR の検証に確かめない項目がなく、
品質保証で実施する項目（人による確かめ）も満たされるなら、変えた振る舞いはどれも実現されている。 -/
theorem Verification.changedBehaviors_realized {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (h : v.itemJustifications = [])
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    ∀ b ∈ d.after.spec.behaviors, d.ChangedBehavior b → b.RealizedBy d.after.code := by
  intro b hb hch x
  obtain ⟨td, htd, htarget, htdcov⟩ := hcov.behavior hb
  cases td with
  | mk target items omission =>
    simp only at htarget
    subst htarget
    obtain ⟨item, hi, hix⟩ := htdcov.checked x (homit _ htd x)
    cases item with
    | check cases m j =>
      simp only [TestDesign.Item.Covers] at hix
      cases m with
      | automated =>
        exact v.items_match hs h htd hi hch x hix
      | ai =>
        exact v.items_match hs h htd hi hch x hix
      | human =>
        exact hqa _ htd _ hi trivial x hix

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

/-- 変更後の振る舞いが実現され、示さない要件がなければ、変更後の要件はどれも成り立つ。 -/
theorem Verification.requirements_hold {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) (hs : ∀ e ∈ automated, e.Observed) (hb : v.itemJustifications = [])
    (hq : Argued.justifications d.after.spec.requirements v.requirements = [])
    (hbase : ∀ b ∈ d.before.spec.behaviors, b.RealizedBy d.before.code)
    (hcov : d.after.spec.Covered)
    (homit : ∀ td ∈ d.after.spec.testDesigns, ∀ x, td.omission x = none)
    (hqa : ∀ td ∈ d.after.spec.testDesigns, ∀ item ∈ td.items, item.QualityAssuranceOnly → item.Matches d.after) :
    ∀ r ∈ d.after.spec.requirements, r.Holds d.after :=
  fun r hr => (v.requirements r hr).holds_of_justification_none
    (Argued.justification_none_of_justifications_nil hq hr)
    (v.behaviors_realized hs hb hbase hcov homit hqa)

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
    (htd : d.after.spec.testDesigns = [TestDesign.mk (.useCase u) [.check [()] .automated "畳み込みの照合"] (fun _ => none)])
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

/-- 検算。加えた外から見える振る舞いの検査設計が自動と人の項目に分かれるとき、PR の検証は自動の項目だけを確かめ、
人の項目は品質保証へ移る。 -/
example (d : Artifact.Diff) (automated : List Evidence) (b : Behavior)
    (_hch : d.ChangedBehavior b) (_hexp : b.Exposed)
    (xs ys : List b.guard.Case)
    (hauto : (∀ e ∈ automated, e.Observed) → ∀ x ∈ xs, b.Matches d.after.code x)
    (htd : d.after.spec.testDesigns =
      [TestDesign.mk (.behavior b)
        [.check xs .automated "自動テストで水準を網羅", .check ys .human "人が意図と照らす"]
        (fun _ => none)])
    (hreq : ∀ r ∈ d.after.spec.requirements, r.ArguedFrom d.after) :
    ∃ v : Verification d automated, v.uncovered = [] := by
  refine ⟨⟨fun r hr => ⟨none, .inl (hreq r hr)⟩, fun td htdm item hi hf => ⟨none, .inl ?_⟩⟩, ?_⟩
  · rw [htd] at htdm
    simp only [List.mem_singleton] at htdm
    subst htdm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨[], by simp, fun ho => hauto (by simpa [TestDesign.Item.method] using ho)⟩
    · exact False.elim (TestDesign.Item.not_forPullRequest_human d b ys _ hf)
  · simp only [Verification.uncovered, Verification.itemJustifications, Argued.justifications, List.append_eq_nil_iff]
    refine ⟨by simp, ?_⟩
    rw [List.flatMap_eq_nil_iff]
    intro ⟨td, htdm⟩ _
    rw [List.filterMap_eq_nil_iff]
    intro ⟨item, hi⟩ _
    by_cases hf : item.ForPullRequest d <;> simp [hf]

end Knowledge.Development
