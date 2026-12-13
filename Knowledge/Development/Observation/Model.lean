import Knowledge.Development.Behavior.Enrich
import Knowledge.Development.Source.Model

/-! # 観測のモデル

実装全体を動かして観測した結果と、仕様の期待値との照合。成果物（断面・置き場所・抽象度）に頼らず、振る舞い・ユースケース・実装だけで読める。 -/

namespace Knowledge.Development

/-! ## 観測される振る舞い

期待される振る舞い（`Behavior`）は、ガードを満たす状態と引数の組ごとに期待値（操作のあとの状態）を持ち、仕様の側にある。
観測される振る舞いは、実装全体が決め、操作を動かしたときに返る新たな状態として現れる。二つをガードを満たす状態と引数の組ごとに照合して、
同じなら、実装全体が振る舞いを実現している。 -/

/-- 観測される振る舞い。実装全体 `impl` で、名前 `op` の操作を、因子 `fs` の状態 `c` と、引数の因子 `ps` の引数 `x` を渡して
動かしたときに返る新たな状態。一つの振る舞いは複数の実装の協調で実現されるので、実装全体が、操作と、状態と引数の組ごとに決める。中身は開かない（状態をそのまま返す値は、
型が空でないことを示すためだけに置く）。 -/
noncomputable opaque Implementation.observe : (impl : List Implementation) → (op : String) → (fs ps : List Factor) →
    Factor.Case fs → Factor.Case ps → Factor.Case fs :=
  fun _ _ _ _ c _ => c

/-- 実装全体が振る舞いを実現する。ガードを満たすどの状態と引数の組を渡しても、実装全体が返す新たな状態が、期待値と同じ。
ガードの外の組では、操作ができないので、照合しない。 -/
def Behavior.RealizedBy (b : Behavior) (impl : List Implementation) : Prop :=
  ∀ x : b.guard.Case, Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expected x

/-- 実現しているなら、ガードを満たすどの状態と引数の組を渡しても、観測は期待値と同じ。 -/
theorem Behavior.RealizedBy.observe_eq {b : Behavior} {impl : List Implementation} (h : b.RealizedBy impl)
    (x : b.guard.Case) : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expected x :=
  h x

/-- 観測が期待値と違う、ガードを満たす状態と引数の組が一つでもあれば、実装全体は振る舞いを実現していない。 -/
theorem Behavior.not_realizedBy_of_case {b : Behavior} {impl : List Implementation} (x : b.guard.Case)
    (hc : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 ≠ b.expected x) : ¬b.RealizedBy impl :=
  fun h => hc (h x)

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
  | _, ⟨_, rfl⟩, _, h, c, x, g => h ⟨(c, x), g⟩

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
ガードの外の組を照合していなくても導ける。 -/
theorem UseCase.realizedBy_of_behaviors {u : UseCase} {fs : List Factor} {bs : List Behavior} {impl : List Implementation}
    (hc : u.Coherent fs bs) (hb : ∀ b ∈ bs, b.RealizedBy impl) : u.RealizedBy fs bs impl := by
  intro c hcs run hr
  obtain ⟨c', hl, he⟩ := hc c hcs run hr
  rw [hl.observe fun st hst => hb _ (UseCase.Step.RunBy.behavior_mem hr st hst)]
  exact he

end Knowledge.Development
