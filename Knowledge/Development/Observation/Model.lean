import Knowledge.Development.Behavior.Enrich
import Knowledge.Development.Source.Model

/-! # 観測のモデル

実装全体を動かして観測した結果と、仕様の期待値との照合。成果物（断面・置き場所・抽象度）に頼らず、振る舞い・ユースケース・実装だけで読める。 -/

namespace Knowledge.Development

/-! ## 観測される振る舞い

受理か拒否かを、操作後の状態と一緒に観測する。同じ状態でも、拒否すべき操作を受理したら一致しない。 -/

/-- 操作の結果。受理後の失敗でも受理の側に状態を持つ。 -/
inductive Behavior.Outcome (fs : List Factor) where
  | accepted (after : Factor.Case fs)
  | refused (after : Factor.Case fs)

/-- 実装全体を動かした結果。仕様のガードに依存させず、不正な受理も観測できるようにする。 -/
noncomputable opaque Implementation.outcome : List Implementation → String → (fs ps : List Factor) →
    Factor.Case fs → Factor.Case ps → Behavior.Outcome fs :=
  fun _ _ _ _ c _ => .accepted c

/-- 操作列で次の一歩に渡す状態。 -/
noncomputable def Implementation.observe (impl : List Implementation) (op : String) (fs ps : List Factor)
    (c : Factor.Case fs) (x : Factor.Case ps) : Factor.Case fs :=
  match Implementation.outcome impl op fs ps c x with
  | .accepted s | .refused s => s

open Classical in
/-- 組ごとの期待。拒否のときは、試せることから拒否後の期待値を取り出す。 -/
noncomputable def Behavior.prediction (b : Behavior) (x : b.Attempt) : Behavior.Outcome b.factors :=
  if h : b.guard x.val.1 x.val.2 then .accepted (b.expected ⟨x.val, h⟩)
  else .refused (x.property h).choose.after

/-- 真の組では、従来の受理後の状態を期待する。 -/
theorem Behavior.prediction_accepted {b : Behavior} (x : b.Attempt) (h : b.guard x.val.1 x.val.2) :
    b.prediction x = .accepted (b.expected ⟨x.val, h⟩) := by
  rw [Behavior.prediction, dite_eq_left h]

/-- 偽の組では、仕様で指定した拒否後の状態まで決まる。 -/
theorem Behavior.prediction_refused {b : Behavior} (x : b.Attempt) (h : ¬b.guard x.val.1 x.val.2)
    {r : Behavior.Refusal x.val.1} (hr : b.refusal x.val.1 x.val.2 h = .ok r) :
    b.prediction x = .refused r.after := by
  rw [Behavior.prediction, dite_eq_right h, Except.ok.inj ((x.property h).choose_spec.symm.trans hr)]

/-- 実装全体が振る舞いを実現する。照合するどの組でも、受理・拒否とその後の状態が一致する。 -/
def Behavior.RealizedBy (b : Behavior) (impl : List Implementation) : Prop :=
  ∀ x : b.Attempt, Implementation.outcome impl b.name b.factors b.params x.val.1 x.val.2 = b.prediction x

/-- 実現しているなら、ガードを満たすどの状態と引数の組を渡しても、観測は期待値と同じ。 -/
theorem Behavior.RealizedBy.observe_eq {b : Behavior} {impl : List Implementation} (h : b.RealizedBy impl)
    (x : b.guard.Case) : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expected x := by
  have he := h (b.accepted x)
  rw [Behavior.prediction_accepted _ x.property] at he
  simp only [Behavior.accepted] at he
  unfold Implementation.observe
  rw [he]

/-- 観測が期待値と違う、ガードを満たす状態と引数の組が一つでもあれば、実装全体は振る舞いを実現していない。 -/
theorem Behavior.not_realizedBy_of_case {b : Behavior} {impl : List Implementation} (x : b.guard.Case)
    (hc : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 ≠ b.expected x) : ¬b.RealizedBy impl :=
  fun h => hc (h.observe_eq x)

/-! ## 観測される畳み込み

実装全体で、具体化した列の操作を順に動かして着いた状態が、ユースケースの期待値に合えば、実装全体はユースケースを実現している。 -/

/-- 一歩を観測する。実装全体 `impl` で、一歩の振る舞いの操作を、状態 `c` と、一歩で渡す引数で動かした新たな状態。 -/
noncomputable def Behavior.Step.observe {fs : List Factor} (st : Behavior.Step fs) (impl : List Implementation)
    (c : Factor.Case fs) : Factor.Case fs :=
  Implementation.observe impl st.behavior.behavior.name fs st.behavior.behavior.params c st.arg

/-- 実装全体がユースケースを実現する。システムの状態の因子 `fs` で、始まりの状態に合うどの状態からも、列を振る舞いの並び `bs` で
どう具体化しても、実装全体で操作を順に動かして着いた状態が、期待値に合う。 -/
def UseCase.RealizedBy (u : UseCase) (fs : List Factor) (bs : List Behavior) (impl : List Implementation) : Prop :=
  ∀ c : Factor.Case fs, c.Agrees u.start → ∀ run : List (Behavior.Step fs), u.Run bs run →
    (run.foldl (fun s st => st.observe impl s) c).Agrees u.expected

/-- 実現された振る舞いは、システムの状態でガードを満たす組でも、観測が期待値と同じ。 -/
theorem Behavior.On.observe_eq : ∀ {fs : List Factor} (b : Behavior.On fs) {impl : List Implementation},
    b.behavior.RealizedBy impl → ∀ (c : Factor.Case fs) (x : Factor.Case b.behavior.params) (g : b.guard c x),
      Implementation.observe impl b.behavior.name fs b.behavior.params c x = b.expected ⟨(c, x), g⟩
  | _, ⟨_, rfl⟩, _, h, c, x, g => h.observe_eq ⟨(c, x), g⟩

/-- 列のどの振る舞いも実現されていれば、ガードを満たして着く道筋では、観測される畳み込みは、着いた状態と同じ。 -/
theorem Behavior.Leads.observe {impl : List Implementation} {fs : List Factor} {run : List (Behavior.Step fs)}
    {c c' : Factor.Case fs} (h : Behavior.Leads run c c') (hr : ∀ st ∈ run, st.behavior.behavior.RealizedBy impl) :
    run.foldl (fun s st => st.observe impl s) c = c' := by
  induction h with
  | nil => rfl
  | @cons st l c c' g _ ih =>
    simp only [List.foldl_cons]
    have he : st.observe impl c = st.behavior.expected ⟨(c, st.arg), g⟩ :=
      Behavior.On.observe_eq st.behavior (hr st List.mem_cons_self) c st.arg g
    rw [he]
    exact ih fun st' hst' => hr st' (List.mem_cons_of_mem _ hst')

/-- 振る舞いと噛み合うユースケースは、振る舞いの並びのどの振る舞いも実現されていれば、実現されている。
振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。噛み合うユースケースは、ガードを満たす道筋だけを通るので、
拒否後の状態を次の一歩に渡す必要はない。 -/
theorem UseCase.realizedBy_of_behaviors {u : UseCase} {fs : List Factor} {bs : List Behavior} {impl : List Implementation}
    (hc : u.Coherent fs bs) (hb : ∀ b ∈ bs, b.RealizedBy impl) : u.RealizedBy fs bs impl := by
  intro c hcs run hr
  obtain ⟨c', hl, he⟩ := hc c hcs run hr
  rw [hl.observe fun st hst => hb _ (UseCase.Step.RunBy.behavior_mem hr st hst)]
  exact he

end Knowledge.Development
