import Knowledge.Development.Persona.Model
import Knowledge.Development.Observation.Model

/-! # ペルソナが実装を使う -/

namespace Knowledge.Development

/-- 選んだ操作。同じ操作でも渡した値で結果が変わるので、引数も残す。 -/
structure Persona.Action where
  name : String             -- 操作名
  params : List Factor      -- 引数の因子
  args : Factor.Case params -- 渡す値

/-- 試行の条件。経過を比べる間は、何を選び得るかと何を達成と見るかを固定する。
選択は関係にして、同じ場面で項目に気づく場合と諦める場合をともに許す。 -/
structure Persona.Trial (fs : List Factor) where
  persona : Persona                 -- 使う個体
  goal : Goal                       -- 今回の目的
  owned : goal ∈ persona.goals      -- 所属するアクターの目的
  impl : List Implementation        -- 使う実装全体
  initial : Factor.Case fs          -- 開始時の状態
  chooses : Goal → List String → List String → Factor.Case fs →
    Option Persona.Action → Prop    -- 目的・背景知識・嗜好・現在の状態から選ぶ操作（none は断念）
  meets : Goal → Factor.Case fs → Prop -- 得られた状態が目的にかなうか

namespace Persona.Trial

variable {fs : List Factor} (t : Trial fs)

/-- 実際に得た結果。途中で次の操作を選ぶときも、終了時も、同じ実装の観測を使う。 -/
noncomputable def result (actions : List Action) : Factor.Case fs :=
  actions.foldl (fun s a => Implementation.observe t.impl a.name fs a.params s a.args) t.initial

/-- その時点での選択。正解の手順を渡さず、それまでに得た状態を見せる。 -/
def Selects (actions : List Action) (next : Option Action) : Prop :=
  t.chooses t.goal t.persona.backgroundKnowledge t.persona.preferences (t.result actions) next

/-- 自分で選んでたどれる経過。開始時にはまだ何も選んでいない。 -/
inductive Trace : List Action → Prop where
  | start : Trace []
  | step {as a} : Trace as → t.Selects as (some a) → Trace (as ++ [a])

/-- 断念。途中でやめた場合と、操作を一つも選べなかった場合を含む。 -/
def GaveUp (actions : List Action) : Prop :=
  t.Trace actions ∧ t.Selects actions none

/-- 目的の達成。自分でたどれた経過について、実装から得た結果で判定する。 -/
def Achieved (actions : List Action) : Prop :=
  t.Trace actions ∧ t.meets t.goal (t.result actions)

/-- 最後の操作を加えた結果は、直前の状態でその操作を動かした観測に限られる。 -/
theorem result_append (as : List Action) (a : Action) :
    t.result (as ++ [a]) = Implementation.observe t.impl a.name fs a.params (t.result as) a.args := by
  simp [result, List.foldl_append]

-- 同じ人が出金に気づかず諦めるか、出金を選んで現金を得る。
example (user : (⟨"ATM の利用者", [⟨"現金を手に入れる"⟩]⟩ : Actor))
    (atm : List Implementation) (s : Factor.Case fs) (cash : Factor.Case fs → Prop)
    (before : ¬cash s) (after : cash (Implementation.observe atm "出金" fs [] s ⟨[], trivial⟩)) :
    let withdraw : Action := ⟨"出金", [], ⟨[], trivial⟩⟩
    let t : Trial fs := {
      persona := ⟨⟨"ATM の利用者", [⟨"現金を手に入れる"⟩]⟩, user, [], ["案内を読みたい"]⟩
      goal := ⟨"現金を手に入れる"⟩
      owned := by simp [Persona.goals]
      impl := atm
      initial := s
      chooses := fun g k p c a => g.description = "現金を手に入れる" ∧ k = [] ∧
        p = ["案内を読みたい"] ∧ c = s ∧ (a = none ∨ a = some withdraw)
      meets := fun _ => cash }
    t.GaveUp [] ∧ ¬t.Achieved [] ∧ t.Achieved [withdraw] := by
  exact ⟨⟨.start, rfl, rfl, rfl, rfl, .inl rfl⟩, fun h => before h.2,
    .step .start ⟨rfl, rfl, rfl, rfl, .inr rfl⟩, after⟩

end Persona.Trial
end Knowledge.Development
