import Knowledge.Development.Behavior.Model

/-! # ユースケースから振る舞いを作る

ユースケースが言及した因子を広げてシステムの状態とし、その上に、ユースケースと噛み合う振る舞いを定める。 -/

namespace Knowledge.Development

/-! ## 部分的な状態と広げ方 -/

/-- 状態 `c` が、部分的な状態 `p` に合う。`p` の因子ごとに、同じ名前の因子が `c` で同じ水準をとる。 -/
def Factor.Case.Agrees {fs ps : List Factor} (c : Factor.Case fs) (p : Factor.Case ps) : Prop :=
  ∀ q ∈ ps.zip p.1, ∃ r ∈ fs.zip c.1, r.1.name = q.1.name ∧ r.2 = q.2

/-- 広げる。`ps` のどの因子にも、同じ名前で、その水準をどれも持つ因子が `fs` にある（水準も因子も足してよい）。 -/
def Factor.Enriches (ps fs : List Factor) : Prop :=
  ∀ f ∈ ps, ∃ f' ∈ fs, f'.name = f.name ∧ ∀ l ∈ f.levels, l ∈ f'.levels

/-! ## システムの状態の上の振る舞い -/

/-- システムの状態の上の振る舞い。振る舞い `behavior` の因子が、システムの因子 `fs` と同じ。 -/
structure Behavior.On (fs : List Factor) where
  behavior : Behavior                  -- 振る舞い
  factors_eq : behavior.factors = fs   -- 因子がシステムの因子と同じ

/-- システムの状態で見たガード。 -/
def Behavior.On.guard : {fs : List Factor} → (b : Behavior.On fs) → Behavior.Guard fs b.behavior.params
  | _, ⟨b, rfl⟩ => b.guard

/-- システムの状態で見た期待値。 -/
def Behavior.On.expected : {fs : List Factor} → (b : Behavior.On fs) → Behavior.Expected fs b.behavior.params b.guard
  | _, ⟨b, rfl⟩ => b.expected

/-- 振る舞いの一歩。当てる振る舞いと、渡す引数。 -/
structure Behavior.Step (fs : List Factor) where
  behavior : Behavior.On fs                     -- 当てる振る舞い
  arg : Factor.Case behavior.behavior.params    -- 渡す引数

/-- 着く。状態 `c` から一歩の列を順に当てると、どの一歩もガードを満たし、状態 `c'` に着く。 -/
inductive Behavior.Leads {fs : List Factor} : List (Behavior.Step fs) → Factor.Case fs → Factor.Case fs → Prop
  | nil (c : Factor.Case fs) : Behavior.Leads [] c c
  | cons {st : Behavior.Step fs} {l : List (Behavior.Step fs)} {c c' : Factor.Case fs}
      (g : st.behavior.guard c st.arg) :
      Behavior.Leads l (st.behavior.expected ⟨(c, st.arg), g⟩) c' → Behavior.Leads (st :: l) c c'

/-! ## 噛み合う -/

/-- 一歩を具体化する。`st` の振る舞いが `s` と同じ名前で、渡す引数が言及した引数に合う。 -/
def UseCase.Step.ConcretizedBy {fs : List Factor} (s : UseCase.Step) (st : Behavior.Step fs) : Prop :=
  st.behavior.behavior.name = s.name ∧ st.arg.Agrees s.arg

/-- 一歩の列を、`bs` の振る舞いで一歩ずつ具体化する。 -/
def UseCase.Step.RunBy {fs : List Factor} (bs : List Behavior) : List UseCase.Step → List (Behavior.Step fs) → Prop
  | [], [] => True
  | s :: ss, st :: sts => (st.behavior.behavior ∈ bs ∧ s.ConcretizedBy st) ∧ UseCase.Step.RunBy bs ss sts
  | _, _ => False

/-- 具体化した列の振る舞いは、振る舞いの並びにある。 -/
theorem UseCase.Step.RunBy.behavior_mem {fs : List Factor} {bs : List Behavior} :
    ∀ {ss : List UseCase.Step} {run : List (Behavior.Step fs)}, UseCase.Step.RunBy bs ss run →
      ∀ st ∈ run, st.behavior.behavior ∈ bs
  | [], [], _, _, hst => by cases hst
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
  | _ :: _, _ :: _, ⟨⟨hb, _⟩, h⟩, st, hst => by
    rcases List.mem_cons.mp hst with rfl | hst
    · exact hb
    · exact UseCase.Step.RunBy.behavior_mem h st hst

/-- ユースケース `u` の列を、`bs` の振る舞いで具体化した列が `run`。 -/
def UseCase.Run {fs : List Factor} (u : UseCase) (bs : List Behavior) (run : List (Behavior.Step fs)) : Prop :=
  UseCase.Step.RunBy bs u.steps run

/-- 振る舞いと噛み合う。始まりに合うどの状態からも、どう具体化しても、どの一歩もガードを満たして、期待値に合う状態に着く。 -/
def UseCase.Coherent (u : UseCase) (fs : List Factor) (bs : List Behavior) : Prop :=
  ∀ c : Factor.Case fs, c.Agrees u.start → ∀ run : List (Behavior.Step fs), u.Run bs run →
    ∃ c', Behavior.Leads run c c' ∧ c'.Agrees u.expected

/-! ## ユースケースと振る舞いの対応 -/

/-- ユースケースの一歩が、振る舞いにある。どの一歩にも、その名前の振る舞いが、振る舞いの並び `bs` にある。 -/
def UseCase.Behaves (u : UseCase) (bs : List Behavior) : Prop :=
  ∀ s ∈ u.steps, ∃ b ∈ bs, b.name = s.name

/-- 振る舞いが、ユースケースから洗い出されている。ユースケースの並び `us` のどれかの一歩が、その名前で指す。 -/
def Behavior.UsedBy (b : Behavior) (us : List UseCase) : Prop :=
  ∃ u ∈ us, ∃ s ∈ u.steps, s.name = b.name

end Knowledge.Development
