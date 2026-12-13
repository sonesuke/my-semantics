import Knowledge.Development.UseCase.Model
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

ユースケースは、始まりの状態に振る舞いを、それぞれ引数を渡して順に当てていく使い方である。実装全体で、列の操作を、
渡した引数で順に動かして着いた状態が、ユースケースの期待値と同じなら、実装全体はユースケースを実現している。 -/

/-- 一歩を観測する。実装全体 `impl` で、一歩の振る舞いの操作を、因子 `fs` の状態 `c` と、一歩で渡した引数で動かした新たな状態。 -/
noncomputable def UseCase.Step.observe (st : UseCase.Step) (impl : List Implementation) {fs : List Factor}
    (c : Factor.Case fs) : Factor.Case fs :=
  Implementation.observe impl st.behavior.name fs st.behavior.params c st.arg

/-- 観測される畳み込み。実装全体 `impl` で、始まりの状態から、列の操作を、渡した引数で順に動かして着いた状態。 -/
noncomputable def UseCase.observe (u : UseCase) (impl : List Implementation) : Factor.Case u.factors :=
  u.steps.foldl (fun s st => st.observe impl s) u.start

/-- 実装全体がユースケースを実現する。始まりの状態から、列の操作を、渡した引数で順に動かして着いた状態が、期待値と同じ。 -/
def UseCase.RealizedBy (u : UseCase) (impl : List Implementation) : Prop :=
  u.observe impl = u.expected

/-- 実現された振る舞いを、操作ができる（因子が合い、ガードを満たす）状態に、引数を渡して当てると、観測は期待値を当てた結果と同じ。 -/
theorem Behavior.RealizedBy.observe_apply {b : Behavior} {impl : List Implementation} (h : b.RealizedBy impl)
    {fs : List Factor} {x : Factor.Case b.params} {c : Factor.Case fs} (ha : b.Allows x c) :
    Implementation.observe impl b.name fs b.params c x = b.apply x c := by
  obtain ⟨hf, g⟩ := ha
  subst hf
  rw [Behavior.apply_of_guard _ g]
  exact h ⟨(c, x), g⟩

/-- 列のどの振る舞いも実現されていて、道筋をたどれれば、観測される畳み込みは、期待値の畳み込みと同じ。列の長さについての帰納法による。
観測が期待値と同じと言えるのはガードを満たす組だけなので、道筋がどの一歩でもガードを満たすことを要る。 -/
theorem Behavior.foldl_observe {impl : List Implementation} {fs : List Factor} :
    ∀ (l : List UseCase.Step) (s : Factor.Case fs), (∀ st ∈ l, st.behavior.RealizedBy impl) → UseCase.WalksFrom l s →
      l.foldl (fun s st => st.observe impl s) s = l.foldl (fun s st => st.apply s) s
  | [], _, _, _ => rfl
  | st :: l, s, h, ⟨ha, hw⟩ => by
      simp only [List.foldl_cons]
      rw [UseCase.Step.observe, (h st List.mem_cons_self).observe_apply ha]
      exact Behavior.foldl_observe l _ (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')) hw

/-- 振る舞いと噛み合うユースケースは、列のどの振る舞いも実現されていれば、実現されている。
振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。噛み合うユースケースは、ガードを満たす道筋だけを通るので、
ガードの外の組を照合していなくても導ける。 -/
theorem UseCase.realizedBy_of_behaviors {u : UseCase} {impl : List Implementation} (hc : u.Coherent)
    (hb : ∀ b ∈ u.behaviors, b.RealizedBy impl) : u.RealizedBy impl := by
  unfold UseCase.RealizedBy UseCase.observe
  rw [Behavior.foldl_observe u.steps u.start (fun st h => hb st.behavior (List.mem_map.mpr ⟨st, h, rfl⟩)) hc.1]
  exact hc.2

end Knowledge.Development
