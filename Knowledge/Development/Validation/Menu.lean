import Knowledge.Development.Validation.Comparison

/-! # 出金の位置を覚えるか、案内を読むか -/

namespace Knowledge.Development.Validation.Menu

/-- 実装と水準の中身は開かず、コードの組と、区別できる二つの表示を用意する。 -/
structure ATM where
  core : Implementation -- 共通の処理
  guide : Implementation -- 案内を加える処理
  balance : Level -- 残高を表示
  cash : Level -- 現金を受け取った
  different : balance ≠ cash -- 残高を見ても出金にはならない
  user : (⟨"利用者", [⟨"現金を得る"⟩]⟩ : Actor) -- 同一の個体

variable (m : ATM)

private def state := [Factor.mk "結果" [m.balance, m.cash]]
private def shown : Factor.Case (state m) := ⟨[m.balance], by simp [state, Factor.Fits]⟩
private def paid : Factor.Case (state m) := ⟨[m.cash], by simp [state, Factor.Fits]⟩
private def empty : Factor.Case [] := ⟨[], trivial⟩
private def action (op : String) : Persona.Action := ⟨op, [], empty⟩
private def code (guided : Bool) := if guided then [m.core, m.guide] else [m.core]

-- 共通の二操作に加え、案内付きだけが「現金はこちら」からも出金できる。
private def execute (guided : Bool) (op : String) (s : Factor.Case (state m)) :=
  if op == "出金" || (guided && op == "現金はこちら") then paid m
  else if op == "照会" then shown m else s

/-- 不透明な観測と例をつなぐ前提。空の実装は含めない。 -/
def ATM.Observed : Prop :=
  ∀ guided op s (x : Factor.Case []),
    Implementation.observe (code m guided) op (state m) [] s x = execute m guided op s

private def spec (op : String) (s : Factor.Case (state m)) : Behavior :=
  ⟨op, state m, [], fun _ _ => True, fun _ => s⟩

/-- 両方とも照会と出金の仕様を満たすが、案内からの出金結果は異なる。 -/
theorem ATM.same_spec (h : m.Observed) :
    code m false ≠ code m true ∧
    (∀ g, (spec m "照会" (shown m)).RealizedBy (code m g) ∧
      (spec m "出金" (paid m)).RealizedBy (code m g)) ∧
    Implementation.observe (code m false) "現金はこちら" (state m) [] (shown m) empty ≠
      Implementation.observe (code m true) "現金はこちら" (state m) [] (shown m) empty := by
  refine ⟨by simp [code], ?_, ?_⟩
  · intro g
    cases g <;> constructor <;> intro x <;> exact h _ _ x.val.1 x.val.2
  · rw [h, h]
    exact fun e => m.different (List.cons.inj (congrArg Subtype.val e)).1

private def trial (guided : Bool) (k : List String) : Persona.Trial (state m) where
  persona := ⟨_, m.user, k, []⟩
  goal := ⟨"現金を得る"⟩
  owned := List.mem_cons_self
  impl := code m guided
  initial := shown m
  chooses := fun _ knowledge _ s a => s = shown m ∧
    (a = some (action "照会") ∨
      if guided then a = some (action "現金はこちら")
      else "出金の位置" ∈ knowledge ∧ a = some (action "出金"))
  meets := fun _ s => s = paid m

private def direct (h : m.Observed) (k : List String) : Outcome (trial m false k) :=
  let time := if "出金の位置" ∈ k then 0 else 60
  .success {
    required := ["出金の位置"]
    learnedAt := time
    known := by simp [Persona.Trial.missing, trial, time]
    startedAt := time
    ready := Nat.le_refl _
    actions := [action "出金"]
    achieved := by
      refine ⟨.step .start ⟨rfl, .inr ?_⟩, h false "出金" (shown m) empty⟩
      simp [Persona.Trial.afterLearning, Persona.Trial.missing, trial]
      exact Classical.em _
    achievedAt := time + 1
    ordered := Nat.le_succ _ }

private def guided (h : m.Observed) (k : List String) : Outcome (trial m true k) :=
  .success {
    required := []
    learnedAt := 0
    known := fun _ => rfl
    startedAt := 0
    ready := Nat.le_refl _
    actions := [action "現金はこちら"]
    achieved := ⟨.step .start ⟨rfl, .inr rfl⟩, h true "現金はこちら" (shown m) empty⟩
    achievedAt := 3
    ordered := by decide }

/-- 初回は案内付きが優れる。位置だけを覚えている場合も、回数だけを増やす場合も逆転する。 -/
theorem ATM.reversals (h : m.Observed) :
    (guided m h []).Better (direct m h []) 1 (by decide) ∧
    (direct m h ["出金の位置"]).Better (guided m h ["出金の位置"]) 1 (by decide) ∧
    (direct m h []).Better (guided m h []) 31 (by decide) := by
  exact ⟨⟨⟨rfl, rfl, (by decide : 3 ≤ 61)⟩, fun e => (by decide : ¬61 ≤ 3) e.2.2⟩,
    ⟨⟨rfl, rfl, (by decide : 1 ≤ 3)⟩, fun e => (by decide : ¬3 ≤ 1) e.2.2⟩,
    ⟨⟨rfl, rfl, (by decide : 91 ≤ 93)⟩, fun e => (by decide : ¬93 ≤ 91) e.2.2⟩⟩

private def plan : UseCase :=
  let t := trial m true []
  ⟨"残高を確認", t.persona, t.goal, t.owned, state m, shown m,
    [⟨t.persona, "照会", [], empty⟩], shown m⟩

private def inquiry := spec m "照会" (shown m)

private theorem agrees : (shown m).Agrees (shown m) :=
  fun q h => ⟨q, h, rfl, rfl⟩

/-- 照会は想定どおり実現され、実際にその列を選んでも現金は得られない。
同じ人が同じ状態から案内を選ぶと、想定を外れて目的を達成する。 -/
theorem ATM.other_route (h : m.Observed) :
    let t := trial m true []
    let u := plan m
    u.RealizedBy (state m) [inquiry m] t.impl ∧
    u.Followed [inquiry m] t [action "照会"] ∧
    (t.result [action "照会"]).Agrees u.expected ∧ ¬t.Achieved [action "照会"] ∧
    ¬u.Followed [inquiry m] t [action "現金はこちら"] ∧ t.Achieved [action "現金はこちら"] := by
  have hr : (plan m).RealizedBy (state m) [inquiry m] (code m true) := by
    intro c _ run hu
    match run with
    | [] => exact False.elim hu
    | _ :: _ :: _ => exact False.elim hu.2
    | ⟨⟨b, _⟩, x⟩ :: [] =>
      have hb : b = inquiry m := List.mem_singleton.mp hu.1.1
      subst b
      change (Implementation.observe (code m true) "照会" (state m) [] c x).Agrees _
      exact (h true "照会" c x).symm ▸ agrees m
  have hf : (plan m).Followed [inquiry m] (trial m true []) [action "照会"] :=
    ⟨rfl, rfl, agrees m, .step .start ⟨rfl, .inl rfl⟩,
      [⟨⟨inquiry m, rfl⟩, empty⟩],
      ⟨⟨List.mem_cons_self, rfl, by simp [Factor.Case.Agrees, empty]⟩, trivial⟩, rfl⟩
  refine ⟨hr, hf, hf.agrees hr, ?_, ?_, .step .start ⟨rfl, .inr rfl⟩,
    h true "現金はこちら" (shown m) empty⟩
  · intro ha
    have e : shown m = paid m := (h true "照会" (shown m) empty).symm.trans ha.2
    exact m.different (List.cons.inj (congrArg Subtype.val e)).1
  · rintro ⟨_, _, _, _, run, hu, he⟩
    cases run with
    | nil => cases he
    | cons st rest =>
      have hn : st.behavior.behavior.name = "照会" := hu.1.2.1
      have he' := congrArg Persona.Action.name (List.cons.inj he).1
      exact (by decide : "照会" ≠ "現金はこちら") (hn.symm.trans he')

end Knowledge.Development.Validation.Menu
