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
/-- 状態と引数を掛け合わせ、指定した条件に合う組を並べる。 -/
noncomputable def Factor.pairs {fs ps : List Factor} (P : Factor.Case fs → Factor.Case ps → Prop) :
    List {p : Factor.Case fs × Factor.Case ps // P p.1 p.2} :=
  ((Factor.cases fs).flatMap fun c => (Factor.cases ps).map fun x => (c, x)).filterMap
    fun p => if h : P p.1 p.2 then some ⟨p, h⟩ else none

/-- 条件に合う組は一覧から漏れない。 -/
theorem Factor.mem_pairs {fs ps : List Factor} (P : Factor.Case fs → Factor.Case ps → Prop)
    (x : {p : Factor.Case fs × Factor.Case ps // P p.1 p.2}) : x ∈ Factor.pairs P := by
  refine List.mem_filterMap.mpr ⟨x.1, List.mem_flatMap.mpr ⟨x.1.1, Factor.mem_cases _ _,
    List.mem_map.mpr ⟨x.1.2, Factor.mem_cases _ _, rfl⟩⟩, ?_⟩
  simp [x.2]

/-- 費用の見積もりで使う、受理する組の一覧。 -/
noncomputable def Behavior.cases (b : Behavior) : List b.guard.Case :=
  Factor.pairs b.guard

/-- ガードを満たす組は、どれも受理の一覧にある。 -/
theorem Behavior.mem_cases (b : Behavior) (x : b.guard.Case) : x ∈ b.cases :=
  Factor.mem_pairs b.guard x

/-- 検査設計で覆う一覧。試せる拒否も含む。 -/
noncomputable def Behavior.attempts (b : Behavior) : List b.Attempt :=
  Factor.pairs b.Checkable

/-- 受理も、外から試せる拒否も、一覧から漏れない。 -/
theorem Behavior.mem_attempts (b : Behavior) (x : b.Attempt) : x ∈ b.attempts :=
  Factor.mem_pairs b.Checkable x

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

/-- 一組の照合。受理・拒否とその後の状態をともに比べる。 -/
def Behavior.Matches (b : Behavior) (impl : List Implementation) (x : b.Attempt) : Prop :=
  Implementation.outcome impl b.name b.factors b.params x.val.1 x.val.2 = b.prediction x

/-- 一覧の全件一致と実現は同じ。 -/
theorem Behavior.realizedBy_iff (b : Behavior) (impl : List Implementation) :
    b.RealizedBy impl ↔ ∀ x ∈ b.attempts, b.Matches impl x :=
  ⟨fun h x _ => h x, fun h x => h x (b.mem_attempts x)⟩

/-- ガードが偽なら、たとえ状態に違いがなくても受理は一致しない。 -/
theorem Behavior.not_matches_of_accepted {b : Behavior} {impl : List Implementation} (x : b.Attempt)
    (h : ¬b.guard x.val.1 x.val.2) {s : Factor.Case b.factors}
    (ha : Implementation.outcome impl b.name b.factors b.params x.val.1 x.val.2 = .accepted s) :
    ¬b.Matches impl x := by
  unfold Behavior.Matches
  rw [ha, Behavior.prediction, dite_eq_right h]
  simp

/-- 拒否が一致すれば、許した位置以外の水準は操作の前のままである。 -/
theorem Behavior.Matches.preserves {b : Behavior} {impl : List Implementation} {x : b.Attempt}
    (hm : b.Matches impl x) (h : ¬b.guard x.val.1 x.val.2) {r : Behavior.Refusal x.val.1}
    (hr : b.refusal x.val.1 x.val.2 h = .ok r) (i : Nat) (hi : i ∉ r.mayChange) :
    (Implementation.observe impl b.name b.factors b.params x.val.1 x.val.2).val[i]? = x.val.1.val[i]? := by
  unfold Behavior.Matches at hm
  rw [Implementation.observe, hm, Behavior.prediction_refused x h hr]
  exact r.preserves i hi

/-- 一歩の照合。システムの状態で実際に渡した組を、振る舞いの照合に戻す。 -/
def Behavior.Step.Matches : {fs : List Factor} → Behavior.Step fs → List Implementation → Factor.Case fs → Prop
  | _, ⟨⟨b, rfl⟩, arg⟩, impl, c => ∃ h, b.Matches impl ⟨(c, arg), h⟩

/-- 観測した状態を次へ渡し、途中の不正な受理や拒否も一歩ごとに検出する。 -/
def Behavior.StepsMatch {fs : List Factor} (impl : List Implementation) :
    List (Behavior.Step fs) → Factor.Case fs → Prop
  | [], _ => True
  | st :: rest, c => st.Matches impl c ∧ Behavior.StepsMatch impl rest (st.observe impl c)

/-- ユースケースの照合。終状態の照合に加え、具体化した列の各段を照合する。品質保証で確かめる。 -/
def UseCase.Matches (u : UseCase) (a : Artifact) : Prop :=
  u.RealizedIn a ∧ ∀ fs, a.spec.StateOn fs → ∀ c : Factor.Case fs, c.Agrees u.start →
    ∀ run, u.Run a.spec.behaviors run → Behavior.StepsMatch a.code run c

/-- ガードを満たす列は、実現された振る舞いだけで各段の照合ができる。 -/
theorem Behavior.Leads.stepsMatch {impl : List Implementation} {fs : List Factor} {run : List (Behavior.Step fs)}
    {c c' : Factor.Case fs} (h : Behavior.Leads run c c') (hr : ∀ st ∈ run, st.behavior.behavior.RealizedBy impl) :
    Behavior.StepsMatch impl run c := by
  induction h with
  | nil => trivial
  | @cons st l c c' g _ ih =>
    have hb := hr st List.mem_cons_self
    constructor
    · rcases st with ⟨⟨b, rfl⟩, arg⟩
      exact ⟨_, hb (b.accepted ⟨(c, arg), g⟩)⟩
    · rw [Behavior.Step.observe, Behavior.On.observe_eq _ hb _ _ g]
      exact ih fun st' hst => hr st' (List.mem_cons_of_mem _ hst)

/-- 既存の噛み合うユースケースは、従来と同じ前提で照合できる。 -/
theorem UseCase.matches_of_behaviors {u : UseCase} {a : Artifact}
    (hc : ∀ fs, a.spec.StateOn fs → u.Coherent fs a.spec.behaviors)
    (hb : ∀ b ∈ a.spec.behaviors, b.RealizedBy a.code) : u.Matches a := by
  refine ⟨fun fs hs => UseCase.realizedBy_of_behaviors (hc fs hs) hb, ?_⟩
  intro fs hs c hcs run hr
  obtain ⟨_, hl, _⟩ := hc fs hs c hcs run hr
  exact hl.stepsMatch fun st hst => hb _ (UseCase.Step.RunBy.behavior_mem hr st hst)

/-- PR が変えた振る舞い。変更後の仕様にある振る舞いのうち、変更前の仕様にない（追加・変更された）もの、
または実装の変更で観測される結果が変わったもの。 -/
def Artifact.Diff.ChangedBehavior (d : Artifact.Diff) (b : Behavior) : Prop :=
  b ∈ d.after.spec.behaviors ∧
    (b ∉ d.before.spec.behaviors ∨
      ∃ x : b.Attempt,
        Implementation.outcome d.before.code b.name b.factors b.params x.1.1 x.1.2 ≠
          Implementation.outcome d.after.code b.name b.factors b.params x.1.1 x.1.2)

/-- 拒否の期待だけを替えても、同じ操作の別の仕様になる。 -/
theorem Behavior.ne_of_refusal {b : Behavior} {r : ∀ c x, ¬b.guard c x → Except String (Behavior.Refusal c)}
    (h : r ≠ b.refusal) : {b with refusal := r} ≠ b := by
  cases b
  simp_all

/-- 検算。拒否の期待だけを替えた操作を PR の検証に含める。 -/
example (d : Artifact.Diff) (b : Behavior) (r : ∀ c x, ¬b.guard c x → Except String (Behavior.Refusal c))
    (h : r ≠ b.refusal) (hb : d.before.spec.behaviors = [b])
    (ha : {b with refusal := r} ∈ d.after.spec.behaviors) : d.ChangedBehavior {b with refusal := r} :=
  ⟨ha, .inl (by rw [hb, List.mem_singleton]; exact Behavior.ne_of_refusal h)⟩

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
    (cases : List b.Attempt) {m : TestDesign.Method} (hm : m.runner = .human) (j : String) :
    ¬(TestDesign.Item.check (t := .behavior b) cases m j).ForPullRequest d := by
  simp [TestDesign.Item.ForPullRequest, hm]

/-- 人が実行する項目は、品質保証の項目である。 -/
theorem TestDesign.Item.qaOnly_human (b : Behavior) (cases : List b.Attempt) {m : TestDesign.Method}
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

/-- 拒否の検査も含め、PR が受け持つ項目を確かめない理由は PR の逸脱に現れる。 -/
theorem Verification.mem_uncovered {d : Artifact.Diff} {automated : List Evidence}
    (v : Verification d automated) {td : TestDesign} (htd : td ∈ d.after.spec.testDesigns)
    {item : TestDesign.Item td.target} (hi : item ∈ td.items) (hf : item.ForPullRequest d)
    {j : Justification} (hj : (v.items td htd item hi hf).justification = some j) : j ∈ v.uncovered := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨⟨td, htd⟩, List.mem_attach _ _, ?_⟩
  refine List.mem_filterMap.mpr ⟨⟨item, hi⟩, List.mem_attach _ _, ?_⟩
  simpa [hf] using hj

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
    have hobs : Implementation.outcome d.before.code b.name b.factors b.params x.1.1 x.1.2 =
        Implementation.outcome d.after.code b.name b.factors b.params x.1.1 x.1.2 :=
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

/-- 検算。拒否の期待だけを替えたときも、外から見える変更に数える。 -/
example (b : Behavior) (r : ∀ c x, ¬b.guard c x → Except String (Behavior.Refusal c))
    (h : r ≠ b.refusal) (he : b.Exposed) :
    Behavior.changes [b] [{b with refusal := r}] = [.modify b {b with refusal := r}] ∧
      (Behavior.Change.modify b {b with refusal := r}).Exposed :=
  ⟨Behavior.changes_replace (l₁ := []) (l₂ := []) (by simp) rfl (Behavior.ne_of_refusal h), Or.inl he⟩

/-- 検算。仕様と操作後の状態が同じでも、拒否から受理に変われば検証対象に戻る。 -/
example (d : Artifact.Diff) (b : Behavior) (hb : b ∈ d.after.spec.behaviors) (x : b.Attempt)
    (s : Factor.Case b.factors)
    (h₁ : Implementation.outcome d.before.code b.name b.factors b.params x.val.1 x.val.2 = .refused s)
    (h₂ : Implementation.outcome d.after.code b.name b.factors b.params x.val.1 x.val.2 = .accepted s) :
    d.ChangedBehavior b :=
  ⟨hb, .inr ⟨x, by rw [h₁, h₂]; simp⟩⟩

/-- 検算。受理後の失敗と同じ状態を返しても、受理すべき組を拒否してはいけない。 -/
example (b : Behavior) (impl : List Implementation) (x : b.guard.Case)
    (hr : Implementation.outcome impl b.name b.factors b.params x.val.1 x.val.2 = .refused (b.expected x)) :
    ¬b.Matches impl (b.accepted x) := by
  rw [Behavior.Matches, Behavior.prediction_accepted _ x.property]
  simp [Behavior.accepted, hr]

/-- 検算。具体化した列が試せる偽の組から始まり、実装が受理したら、終状態にかかわらず一致しない。 -/
example (u : UseCase) (a : Artifact) (b : Behavior) (x : b.Attempt)
    (hs : a.spec.StateOn b.factors) (hc : x.val.1.Agrees u.start)
    (rest : List (Behavior.Step b.factors))
    (hr : u.Run a.spec.behaviors (⟨⟨b, rfl⟩, x.val.2⟩ :: rest))
    (hg : ¬b.guard x.val.1 x.val.2) (s : Factor.Case b.factors)
    (ha : Implementation.outcome a.code b.name b.factors b.params x.val.1 x.val.2 = .accepted s) :
    ¬u.Matches a := by
  intro hm
  obtain ⟨⟨_, h⟩, _⟩ := hm.2 _ hs _ hc _ hr
  exact Behavior.not_matches_of_accepted x hg ha h

/-- 検算。無権限の削除を受理したら、観測・一組の照合・その組を含む検査項目のどれも通らない。
拒否を返しても記事を消していれば通らない。記事を残し、表示だけを変えるのが正しい。 -/
example (a : Artifact) (present deleted blank denied admin guest : Level)
    (hd : deleted ≠ present) (hg : guest ≠ admin) :
    let fs : List Factor := [⟨"記事", [present, deleted]⟩, ⟨"表示", [blank, denied]⟩]
    let ps : List Factor := [⟨"権限", [admin, guest]⟩]
    let before : Factor.Case fs := ⟨[present, blank], by simp [fs, Factor.Fits]⟩
    let gone : Factor.Case fs := ⟨[deleted, blank], by simp [fs, Factor.Fits]⟩
    let kept : Factor.Case fs := ⟨[present, denied], by simp [fs, Factor.Fits]⟩
    let arg : Factor.Case ps := ⟨[guest], by simp [ps, Factor.Fits]⟩
    let b : Behavior := {
      name := "削除", factors := fs, params := ps
      guard := fun _ x => x.val = [admin]
      expected := fun _ => gone
      refusal := fun c _ _ => by
        classical
        exact if h : c = before then .ok ⟨kept, [1], by
          subst c
          intro i hi
          match i with
          | 0 => rfl
          | 1 => simp at hi
          | _ + 2 => rfl⟩ else .ok ⟨c, [], fun _ _ => rfl⟩ }
    let result := Implementation.outcome a.code b.name fs ps before arg
    ∃ x : b.Attempt, x.val = (before, arg) ∧
      (b.Matches a.code x ↔ result = .refused kept) ∧
      (result = .refused gone → ¬b.Matches a.code x) ∧
      (result = .accepted gone → ¬b.RealizedBy a.code ∧ ¬b.Matches a.code x ∧
        ¬(TestDesign.Item.check (t := .behavior b) [x] (.e2e .ci) "拒否・記事・表示").Matches a) := by
  intro fs ps before gone kept arg b result
  have hg' : ¬b.guard before arg := by simp [b, arg, hg]
  have hr : ∃ r, b.refusal before arg hg' = .ok r ∧ r.after = kept := by simp [b]
  obtain ⟨r, hr, hk⟩ := hr
  let x : b.Attempt := ⟨(before, arg), fun _ => ⟨r, hr⟩⟩
  have he : b.Matches a.code x ↔ result = .refused kept := by
    rw [Behavior.Matches, Behavior.prediction_refused x hg' hr, hk]
  refine ⟨x, rfl, he, ?_, ?_⟩
  · intro h hm
    have eq := Behavior.Outcome.refused.inj (h.symm.trans (he.mp hm))
    exact hd (List.cons.inj (congrArg Subtype.val eq)).1
  · intro ha
    have hn := Behavior.not_matches_of_accepted (impl := a.code) x hg' ha
    exact ⟨fun h => hn (h x), hn, fun h => hn (h x List.mem_cons_self)⟩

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
    (xs ys : List b.Attempt)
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
