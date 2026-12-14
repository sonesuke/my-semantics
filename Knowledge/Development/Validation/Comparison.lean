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

end Validation
end Knowledge.Development
