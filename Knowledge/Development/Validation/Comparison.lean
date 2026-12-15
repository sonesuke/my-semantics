import Knowledge.Development.Validation.Cost
import Knowledge.Discipline.Model

/-! # 同じ目的で実装を比べる -/

namespace Knowledge.Development

variable {fs : List Factor}

/-- 想定した列との照合。具体化の際に補った引数も含めて、選んだ操作と順番に照らす。 -/
def UseCase.Followed (u : UseCase) (bs : List Behavior) (t : Persona.Trial fs)
    (as : List Persona.Action) : Prop :=
  t.persona = u.subject ∧ t.goal = u.goal ∧ t.initial.Agrees u.start ∧ t.Trace as ∧
    ∃ run : List (Behavior.Step fs), u.Run bs run ∧
      run.map (fun st => (⟨st.behavior.behavior.name, st.behavior.behavior.params, st.arg⟩ :
        Persona.Action)) = as

/-- 想定した列をたどれば、実現の証拠から実際の終了状態についても言える。 -/
theorem UseCase.Followed.agrees {u : UseCase} {bs : List Behavior} {t : Persona.Trial fs}
    {as : List Persona.Action} (h : u.Followed bs t as) (hr : u.RealizedBy fs bs t.impl) :
    (t.result as).Agrees u.expected := by
  obtain ⟨_, _, hs, _, run, hu, rfl⟩ := h
  simpa only [Persona.Trial.result, List.foldl_map, Behavior.Step.observe] using hr t.initial hs run hu

/-- 期待に合う状態がすべて目的を満たすなら、想定した手順の実現から達成を導ける。 -/
theorem UseCase.Followed.achieved {u : UseCase} {bs : List Behavior} {t : Persona.Trial fs}
    {as : List Persona.Action} (h : u.Followed bs t as) (hr : u.RealizedBy fs bs t.impl)
    (sufficient : ∀ s : Factor.Case fs, s.Agrees u.expected → t.meets u.goal s) :
    t.Achieved as := by
  refine ⟨h.2.2.2.1, ?_⟩
  rw [h.2.1]
  exact sufficient _ (h.agrees hr)

/-- 期待と目的が両立しなければ、実現済みの手順との照合は達成した試行では成立しない。 -/
theorem UseCase.not_followed_of_achieved {u : UseCase} {bs : List Behavior} {t : Persona.Trial fs}
    {as : List Persona.Action} (hr : u.RealizedBy fs bs t.impl)
    (miss : ∀ s : Factor.Case fs, s.Agrees u.expected → ¬t.meets u.goal s)
    (ha : t.Achieved as) : ¬u.Followed bs t as := by
  intro h
  exact miss _ (h.agrees hr) (h.2.1 ▸ ha.2 : t.meets u.goal (t.result as))

/-- 主体と目的が一致し、初期状態が開始条件に合う試行を考える。
想定した手順が実現され、期待と目的が両立しなければ、達成した操作列はどの想定列とも異なる。 -/
theorem UseCase.actions_ne_of_achieved {u : UseCase} {bs : List Behavior} {t : Persona.Trial fs}
    {as : List Persona.Action} (hp : t.persona = u.subject) (hg : t.goal = u.goal)
    (hs : t.initial.Agrees u.start) (hr : u.RealizedBy fs bs t.impl)
    (miss : ∀ s : Factor.Case fs, s.Agrees u.expected → ¬t.meets u.goal s)
    (ha : t.Achieved as) (run : List (Behavior.Step fs)) (hu : u.Run bs run) :
    as ≠ run.map (fun st => (⟨st.behavior.behavior.name, st.behavior.behavior.params, st.arg⟩ :
      Persona.Action)) := by
  intro heq
  exact u.not_followed_of_achieved hr miss ha ⟨hp, hg, hs, ha.1, run, hu, heq.symm⟩

namespace Validation

/-- 実装を使った一回の記録。断念しても既に目的がかなっていれば未達に数えない。 -/
inductive Outcome (t : Persona.Trial fs) where
  | success (use : t.Use)
  | failure (actions : List Persona.Action) (trace : t.Trace actions) (miss : ¬t.Achieved actions)

variable {gs : List Factor} {a : Persona.Trial fs} {b : Persona.Trial gs}

/-- 同じ人の同じ目的での比較。両方未達なら同列とし、達成同士だけ時間の程度で比べる。 -/
def Outcome.NoWorse (x : Outcome a) (y : Outcome b) (n : Nat) (hn : 0 < n) : Prop :=
  a.persona = b.persona ∧ a.goal = b.goal ∧
    match x, y with
    | .success u, .success v => Discipline.NoWorse (fun c : Cost => c.total n hn) u.cost v.cost
    | .failure .., .success .. => False
    | _, _ => True

/-- 同点を除いた優劣。 -/
def Outcome.Better (x : Outcome a) (y : Outcome b) (n : Nat) (hn : 0 < n) : Prop :=
  x.NoWorse y n hn ∧ ¬y.NoWorse x n hn

/-- すぐに諦めても、達成より上にも同点にもならない。 -/
theorem Outcome.success_better (u : a.Use) (hp : a.persona = b.persona) (hg : a.goal = b.goal)
    {as} (h : b.GaveUp as) (hm : ¬b.Achieved as) (n : Nat) (hn : 0 < n) :
    (success u).Better (failure as h.1 hm) n hn :=
  ⟨⟨hp, hg, trivial⟩, fun h => h.2.2⟩

/-- 同じ人が同じ目的を達成した二つの記録では、総費用が小さい側が優れる。 -/
theorem Outcome.better_iff (u : a.Use) (v : b.Use) (hp : a.persona = b.persona)
    (hg : a.goal = b.goal) (n : Nat) (hn : 0 < n) :
    (success u).Better (success v) n hn ↔ u.cost.total n hn < v.cost.total n hn := by
  simp only [Better, NoWorse, Discipline.NoWorse, hp, hg, true_and]
  omega

/-- 初回に劣っても、一回の利用が短ければ、十分な回数で必ず逆転する。 -/
theorem Outcome.eventually_better (u : a.Use) (v : b.Use)
    (first : (success v).Better (success u) 1 (by decide)) (fast : u.cost.use < v.cost.use) :
    ∃ k : Nat, ∀ n : Nat, ∀ hn : 0 < n, k ≤ n → (success u).Better (success v) n hn := by
  refine ⟨u.cost.learning - v.cost.learning + 1, ?_⟩
  intro n hn h
  rw [better_iff u v first.1.1.symm first.1.2.1.symm, Cost.cheaper_iff fast]
  exact Nat.lt_of_lt_of_le h (Nat.le_mul_of_pos_right n (by omega))

/-- 必要な知識を既に持ち、一回の利用が短ければ、初回から優れる。 -/
theorem Outcome.better_of_known (u : a.Use) (v : b.Use) (hp : a.persona = b.persona)
    (hg : a.goal = b.goal) (known : a.missing u.required = []) (fast : u.cost.use < v.cost.use)
    (n : Nat) (hn : 0 < n) : (success u).Better (success v) n hn := by
  rw [better_iff u v hp hg, Cost.cheaper_iff fast]
  have hz : u.cost.learning = 0 := u.known known
  rw [hz, Nat.zero_sub]
  exact Nat.mul_pos hn (by omega)

end Validation
end Knowledge.Development
