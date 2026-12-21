import Knowledge.Development.UseCase.Model

/-! # 振る舞いのモデル

ユースケースの状態（因子と水準）の上に、期待される振る舞い（`Behavior`）を定める。 -/

namespace Knowledge.Development

/-- ガード。状態と引数の組で、操作を受理する条件。 -/
abbrev Behavior.Guard (fs ps : List Factor) : Type :=
  Factor.Case fs → Factor.Case ps → Prop

/-- ガードを満たす組。操作ができる状態と引数の組。 -/
abbrev Behavior.Guard.Case {fs ps : List Factor} (g : Behavior.Guard fs ps) : Type :=
  {x : Factor.Case fs × Factor.Case ps // g x.1 x.2}

/-- 期待値。ガードを満たす組（`Behavior.Guard.Case`）から、操作のあとの状態への写像。受理後の業務上の失敗も、この状態で表す。
操作の前と同じ因子の状態なので、そのまま次の振る舞いの状態にできる。 -/
abbrev Behavior.Expected (fs ps : List Factor) (g : Behavior.Guard fs ps) : Type :=
  g.Case → Factor.Case fs

/-- 拒否後の期待値。許す変化を因子の位置で指定し、ほかの因子には操作前の水準を残す。
許した因子も、観測時には指定した水準と照合する。 -/
structure Behavior.Refusal {fs : List Factor} (before : Factor.Case fs) where
  after : Factor.Case fs  -- 拒否後の状態
  mayChange : List Nat    -- 変化を許す位置（先頭は 0）
  preserves : ∀ i ∉ mayChange, after.val[i]? = before.val[i]?  -- 禁止した効果は起きない

/-- 期待される振る舞い。成果物が何をするか。振る舞いは操作で、状態と引数をとり、ガードを満たせば、操作のあとの状態（期待値）を返す。
引数は、操作のたびに外から渡され、状態に残らない値（入れる ID など）。操作は名前で区別する。 -/
structure Behavior where
  name : String                                 -- 操作の名前
  factors : List Factor                         -- 因子（状態）
  params : List Factor                          -- 引数の因子（操作が受け取る値）
  guard : Behavior.Guard factors params         -- ガード
  expected : Behavior.Expected factors params guard  -- 受理後の期待値
  refusal : ∀ c x, ¬guard c x → Except String (Behavior.Refusal c)  -- 試せない理由か、拒否後の期待値

/-- 照合する組。受理する組はすべて残し、偽の組だけは外から試せるものに限る。 -/
def Behavior.Checkable (b : Behavior) (c : Factor.Case b.factors) (x : Factor.Case b.params) : Prop :=
  ∀ h : ¬b.guard c x, ∃ r, b.refusal c x h = .ok r

/-- 照合する状態と引数を、照合できる根拠と一緒に持つ。 -/
abbrev Behavior.Attempt (b : Behavior) : Type :=
  {p : Factor.Case b.factors × Factor.Case b.params // b.Checkable p.1 p.2}

/-- 受理する組は必ず照合する。 -/
def Behavior.accepted (b : Behavior) (x : b.guard.Case) : b.Attempt :=
  ⟨x.val, fun h => (h x.property).elim⟩

/-- 試せないとした偽の組は、拒否を観測したことにできない。 -/
theorem Behavior.Attempt.not_error {b : Behavior} (x : b.Attempt) (h : ¬b.guard x.val.1 x.val.2)
    (reason : String) : b.refusal x.val.1 x.val.2 h ≠ .error reason := by
  obtain ⟨r, hr⟩ := x.property h
  rw [hr]
  simp

/-! ## 外から見える振る舞い

外から見える振る舞いは、変えて本番に出ると、利用者の操作やデータが残るので、戻せない。取り返しのつかなさの源である。 -/

/-- 外から見える。振る舞いが、成果物の外の利用者から観測できる（ログイン画面の「送る」）。どの振る舞いが外から見えるかは、人が判定する。 -/
opaque Behavior.Exposed : Behavior → Prop

/-- 振る舞いの並びが、同じ状態の上にある。どの振る舞いも、因子の並び `fs` の上の操作である。 -/
def Behavior.SameState (bs : List Behavior) (fs : List Factor) : Prop :=
  ∀ b ∈ bs, b.factors = fs

end Knowledge.Development
