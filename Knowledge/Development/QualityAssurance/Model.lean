import Knowledge.Development.Behavior.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Development.Requirement.Model
import Knowledge.Discipline.Model

/-! # 検査設計 -/

namespace Knowledge.Development

open Knowledge.Discipline (Typed Accepts Admits NoWorse Justification)

/-- 検査設計の対象。名前だけで結ぶと、同じ名前の振る舞いに水準を足しても古い設計が通ってしまう。 -/
inductive TestDesign.Target where
  | behavior (b : Behavior)
  | useCase (u : UseCase)
  | constraint (c : Constraint)

/-- 覆う単位。受理する組と試せる拒否を含む状態と引数の組を漏れなく見る。操作列の照合と制約への適合は、それぞれ全体で一つ。 -/
def TestDesign.Target.Case : TestDesign.Target → Type
  | .behavior b => b.Attempt
  | .useCase _ | .constraint _ => Unit

/-! ## 検査の手段

手段の違いは二つの軸に分かれる。何を相手にするか（範囲）で証拠の強さが決まり、誰が実行するか（実行者）で繰り返しの費用が決まる。
どの手段も実装を動かして仕様と照らし、手段で照らす相手は変わらない。 -/

/-- 範囲。何を相手にするかで、証拠の強さが決まる。 -/
inductive TestDesign.Scope where
  | e2e   -- 実装の全体を動かして振る舞いを観測する（`Behavior.Matches`）
  | unit  -- 部品を確かめる。振る舞いは観測しないので、部品から振る舞いへは論証が要る
  deriving DecidableEq

/-- 範囲の隔たり。証拠から振る舞いまでに挟む論証の段の数。e2e は振る舞いそのものを観測するので 0、
unit は部品から振る舞いへの論証を挟むので 1。隔たりが小さいほど、証拠は強い。 -/
def TestDesign.Scope.gap : TestDesign.Scope → Nat
  | .e2e => 0
  | .unit => 1

/-- 実行者。誰が実行するかで、繰り返しの費用が決まる。 -/
inductive TestDesign.Runner where
  | ci     -- CI（仕様の期待値をテストコードに書き写し、機械が走らせて照らす）
  | ai     -- AI（AI が実装を動かして仕様と照らす）
  | human  -- 人（人が実装を動かして仕様と照らす）
  deriving DecidableEq

/-- 実行者の繰り返しの費用の順位。同じ確かめを繰り返すたびにかかる費用で、CI は機械が走らせるので人の手がかからず最も安く、
AI はそのたびに独立した主体が実装を動かして記録を残すぶんかかり、人はそのたびに認知と操作を払うので最も高い。
値は順位だけを表し、人が払う費用の量は開発者の物差し（`Developer.check`）で測る。 -/
def TestDesign.Runner.cost : TestDesign.Runner → Nat
  | .ci => 0
  | .ai => 1
  | .human => 2

/-- 人は、繰り返しの費用が最も高い実行者である。 -/
theorem TestDesign.Runner.cost_le_human (r : TestDesign.Runner) : r.cost ≤ TestDesign.Runner.human.cost := by
  cases r <;> decide

/-- 繰り返しの費用が人より安い実行者は、人でない実行者（CI と AI）である。 -/
theorem TestDesign.Runner.cost_lt_human_iff (r : TestDesign.Runner) :
    r.cost < TestDesign.Runner.human.cost ↔ r ≠ .human := by
  cases r <;> decide

/-- 検査の手段。範囲と実行者の組で、unit の実行者は CI に限る（型の段）。AI と人は実装を外から動かすので、
部品だけを確かめる手段にならない。unit を AI や人が実行する手段は、そもそも書けない。 -/
abbrev TestDesign.Method : Type :=
  Typed fun (p : TestDesign.Scope × TestDesign.Runner) => p.1 = .unit → p.2 = .ci

/-- 手段の範囲。 -/
def TestDesign.Method.scope (m : TestDesign.Method) : TestDesign.Scope := m.val.1

/-- 手段の実行者。 -/
def TestDesign.Method.runner (m : TestDesign.Method) : TestDesign.Runner := m.val.2

/-- e2e の手段。実行者は CI・AI・人のどれでもよい。 -/
def TestDesign.Method.e2e (r : TestDesign.Runner) : TestDesign.Method :=
  ⟨(.e2e, r), fun h => nomatch h⟩

/-- unit の手段。実行者は CI。 -/
def TestDesign.Method.unit : TestDesign.Method :=
  ⟨(.unit, .ci), fun _ => rfl⟩

/-- 範囲と実行者が同じなら、同じ手段である。 -/
theorem TestDesign.Method.ext' {m m' : TestDesign.Method} (hs : m.scope = m'.scope) (hr : m.runner = m'.runner) :
    m = m' :=
  Subtype.ext (Prod.ext hs hr)

/-- unit の手段は一つで、その実行者は CI である。 -/
theorem TestDesign.Method.eq_unit {m : TestDesign.Method} (h : m.scope = .unit) : m = .unit :=
  TestDesign.Method.ext' h (m.property h)

/-- e2e の手段は、実行者で決まる。 -/
theorem TestDesign.Method.eq_e2e {m : TestDesign.Method} (h : m.scope = .e2e) : m = .e2e m.runner :=
  TestDesign.Method.ext' h rfl

/-! ## 手段の順位 -/

/-- 手段 `m` は `m'` より下でない（順位）。範囲の隔たりを先に比べ、同じときだけ実行者の繰り返しの費用を比べる（辞書式）。
段ごとに程度の規則（`NoWorse`）で比べ、前の段が同じときだけ次の段に進む。重みをつけて足さないので、
証拠の強さの差は、繰り返しの費用のどんな差でも埋め合わせられない。 -/
def TestDesign.Method.NoLower (m m' : TestDesign.Method) : Prop :=
  NoWorse (·.scope.gap) m m' ∧ (m'.scope.gap = m.scope.gap → NoWorse (·.runner.cost) m m')

instance : DecidableRel TestDesign.Method.NoLower := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- どの手段も、自分より下でない。 -/
theorem TestDesign.Method.NoLower.refl (m : TestDesign.Method) : m.NoLower m :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- 下でないことは、重ねられる。 -/
theorem TestDesign.Method.NoLower.trans {m m' m'' : TestDesign.Method} (h : m.NoLower m') (h' : m'.NoLower m'') :
    m.NoLower m'' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only [NoWorse] at *
  refine ⟨Nat.le_trans h1 h1', fun he => ?_⟩
  exact Nat.le_trans (h2 (by omega)) (h2' (by omega))

/-- どの二つの手段も、順位で比べられる。 -/
theorem TestDesign.Method.NoLower.total (m m' : TestDesign.Method) : m.NoLower m' ∨ m'.NoLower m := by
  simp only [TestDesign.Method.NoLower, NoWorse]
  omega

/-- CI の e2e は、どの手段よりも下でない（一番上）。 -/
theorem TestDesign.Method.top (m : TestDesign.Method) : (TestDesign.Method.e2e .ci).NoLower m := by
  simp only [TestDesign.Method.NoLower, NoWorse, TestDesign.Method.e2e, TestDesign.Method.scope,
    TestDesign.Method.runner, TestDesign.Scope.gap, TestDesign.Runner.cost]
  omega

/-- 範囲の強さが先に効く。どの実行者の e2e も unit より上で、unit はどの e2e より下である。 -/
theorem TestDesign.Method.e2e_above_unit (r : TestDesign.Runner) :
    (TestDesign.Method.e2e r).NoLower .unit ∧ ¬TestDesign.Method.unit.NoLower (.e2e r) := by
  cases r <;> decide

/-- 手段の順位は、上から CI の e2e、AI の e2e、人の e2e、CI の unit。前の手段は、後のどの手段よりも真に上である。 -/
theorem TestDesign.Method.ranking :
    [TestDesign.Method.e2e .ci, .e2e .ai, .e2e .human, .unit].Pairwise
      fun m m' => m.NoLower m' ∧ ¬m'.NoLower m := by
  decide

/-! ## 検査項目 -/

/-- 検査項目。手段を選んだ判断を項目に残す。試行は対のユースケースの主体と目的で行う。
意図や目的と照らすことは仕様と照らす検証ではなく妥当性確認の側にあり、品質保証ではこの試行として実施する。
試行では操作をペルソナが選ぶので、組み合わせを指定して照らす項目とは別に扱う。 -/
inductive TestDesign.Item : TestDesign.Target → Type where
  | check {t : TestDesign.Target} (cases : List t.Case) (method : TestDesign.Method) (judgment : String) : Item t
  | trial {u : UseCase} (persona : Persona) (goal : Goal) (subject : persona = u.subject)
      (purpose : goal = u.goal) (judgment : String) : Item (.useCase u)

/-- 項目の受け持ち。試行で確かめるのは目的を達成できるかで、個々の操作の組み合わせには数えない。 -/
def TestDesign.Item.Covers {t : TestDesign.Target} (i : TestDesign.Item t) (x : t.Case) : Prop :=
  match i with
  | .check cases _ _ => x ∈ cases
  | .trial .. => True

/-- 照らす。項目 `i` が、組み合わせ `x` を手段 `m` で仕様と照らす。試行は仕様ではなく目的と照らすので、どの組み合わせも照らさない。 -/
def TestDesign.Item.Checks {t : TestDesign.Target} (i : TestDesign.Item t) (x : t.Case) (m : TestDesign.Method) : Prop :=
  match i with
  | .check cases m' _ => x ∈ cases ∧ m' = m
  | .trial .. => False

/-- 観測できる。要件 `r` が成り立つかを、有限の観測から論証で導ける。すべての入力についての主張、ある行為をしないこと、
範囲の開いた条件などは、有限の観測では確かめきれないので、観測できない。どの要件が観測できるかは、人が判定する。 -/
opaque Requirement.Observable : Requirement → Prop

/-- 対象一つの検査設計。省略の理由と、一番上の手段から下りた理由と、重ねて確かめた理由を、対象の組ごとに残す。
観測できない要件の理由も、その要件の出どころを対象にする設計に残す。要件は検査の対象ではないので、設計に要件が現れるのはこの理由だけである。 -/
structure TestDesign where
  target : TestDesign.Target                  -- 対の仕様の項目
  items : List (TestDesign.Item target)        -- 検査項目
  omission : target.Case → Option Justification -- 覆わない部分の理由
  descent : target.Case → Option Justification  -- 一番上の手段から下りた理由
  overlap : target.Case → Option Justification  -- 重ねて確かめた理由
  unobservable : Requirement → Option Justification -- 観測できない要件の、観測できない理由

/-- 項目を合わせて覆う。覆わない組にはその組の理由を要する（逸脱＋理由の段）。 -/
def TestDesign.Covers (d : TestDesign) : Prop :=
  ∀ x, Admits (∃ i ∈ d.items, i.Covers x) (d.omission x = some ·)

/-- 理由のない組は、どれかの検査項目で確かめる。 -/
theorem TestDesign.Covers.checked {d : TestDesign} (h : d.Covers) (x : d.target.Case)
    (hx : d.omission x = none) : ∃ i ∈ d.items, i.Covers x := by
  rcases h x with checked | ⟨_, reason⟩
  · exact checked
  · simp [hx] at reason

/-! ## 手段の選び方

組み合わせごとに、届く一番上の手段で一度だけ確かめる。下りた所と重ねた所には理由が残り、取り返しのつかない組み合わせを e2e より下に下ろすなら、
下りた理由に、観測せずに出してよいことの論証を持つ。 -/

/-- 届く。手段 `m` で、対象 `t` の組み合わせ `x` を確かめられる。外から届かない組み合わせには e2e が届かず、
CI で再現できない観測には CI が届かない。どの手段が届くかは、人が判定する。 -/
opaque TestDesign.Target.Reaches (t : TestDesign.Target) : t.Case → TestDesign.Method → Prop

/-- 部品からの論証。理由 `j` が、部品を確かめれば、対象 `t` の組み合わせ `x` で仕様が満たされると論じる。
論証が成り立つかは、人が判定する。 -/
opaque TestDesign.Target.PartsArgument (t : TestDesign.Target) : t.Case → Justification → Prop

/-- 取り返しがつかない。対象 `t` の組み合わせ `x` を間違えたまま出すと、戻せない。外から見える振る舞い（`Behavior.Exposed`）では、
利用者の操作やデータが残る。どの組み合わせが取り返しのつかないかは、人が判定する。 -/
opaque TestDesign.Target.Irreversible (t : TestDesign.Target) : t.Case → Prop

/-- 観測せずに出してよいことの論証。理由 `j` が、対象 `t` の取り返しのつかない組み合わせ `x` を、振る舞いを観測しないまま
部品からの論証だけで出してよいと論じる。部品からの論証（`TestDesign.Target.PartsArgument`）が、部品から振る舞いが成り立つと論じるのに対し、
こちらはその論証を誤ったまま出しても戻せないことを引き受ける根拠を論じる。論証が成り立つかは、人が判定する。 -/
opaque TestDesign.Target.IrreversibleArgument (t : TestDesign.Target) : t.Case → Justification → Prop

/-- 一番上。手段 `m` は対象 `t` の組み合わせ `x` に届き、届くどの手段よりも下でない。届かない手段は、順位が上でも使えない。 -/
def TestDesign.Target.Highest (t : TestDesign.Target) (x : t.Case) (m : TestDesign.Method) : Prop :=
  t.Reaches x m ∧ ∀ m', t.Reaches x m' → m.NoLower m'

/-- CI の e2e が届くなら、それが一番上の手段である。 -/
theorem TestDesign.Target.highest_e2e_ci {t : TestDesign.Target} {x : t.Case} (h : t.Reaches x (.e2e .ci)) :
    t.Highest x (.e2e .ci) :=
  ⟨h, fun m' _ => TestDesign.Method.top m'⟩

/-- 一番上の手段で確かめる（逸脱＋理由の段）。項目が照らす組み合わせごとに、使う手段が e2e で、かつ届く一番上の手段（`TestDesign.Target.Highest`）であるか、組み合わせに届く手段に下りた理由を持つ。
unit は振る舞いを観測しないので、unit の項目はいつも理由を持ち、その理由は部品から振る舞いへの論証である。
項目ごとに判定するので、一番上の手段で確かめたうえで下の手段で重ねる項目も、重ねた理由（`TestDesign.overlap`）とは別に、下りた理由を持つ。 -/
def TestDesign.Ranked (d : TestDesign) : Prop :=
  ∀ i ∈ d.items, ∀ x m, i.Checks x m →
    Admits (m.scope = .e2e ∧ d.target.Highest x m)
      (fun j => d.descent x = some j ∧ d.target.Reaches x m ∧ (m.scope = .unit → d.target.PartsArgument x j))

/-- 下りた理由の有無によらず、使う手段は組み合わせに届く。 -/
theorem TestDesign.Ranked.reaches {d : TestDesign} (h : d.Ranked) {i : TestDesign.Item d.target} (hi : i ∈ d.items)
    {x : d.target.Case} {m : TestDesign.Method} (hc : i.Checks x m) : d.target.Reaches x m := by
  rcases h i hi x m hc with ⟨_, ht⟩ | ⟨_, _, hr, _⟩
  · exact ht.1
  · exact hr

/-- 下りた理由のない組み合わせは、届く一番上の手段の e2e で確かめている。 -/
theorem TestDesign.Ranked.highest {d : TestDesign} (h : d.Ranked) {i : TestDesign.Item d.target} (hi : i ∈ d.items)
    {x : d.target.Case} {m : TestDesign.Method} (hc : i.Checks x m) (hx : d.descent x = none) :
    m.scope = .e2e ∧ d.target.Highest x m := by
  rcases h i hi x m hc with top | ⟨_, reason, _⟩
  · exact top
  · simp [hx] at reason

/-- unit の項目が照らす組み合わせは、部品から振る舞いへの論証を、下りた理由に持つ。 -/
theorem TestDesign.Ranked.unit_argued {d : TestDesign} (h : d.Ranked) {i : TestDesign.Item d.target} (hi : i ∈ d.items)
    {x : d.target.Case} (hc : i.Checks x .unit) :
    ∃ j, d.descent x = some j ∧ d.target.PartsArgument x j := by
  rcases h i hi x _ hc with ⟨he, _⟩ | ⟨j, reason, _, hp⟩
  · cases he
  · exact ⟨j, reason, hp rfl⟩

/-- 重ねる。項目 `i'` が、項目 `i` の照らす組み合わせ `x` を、`i` の手段と同じか下の手段で重ねて照らす。 -/
def TestDesign.Item.Overlaps {t : TestDesign.Target} (i i' : TestDesign.Item t) (x : t.Case) : Prop :=
  ∃ m m', i.Checks x m ∧ i'.Checks x m' ∧ m.NoLower m'

/-- 一度だけ確かめる（逸脱＋理由の段）。項目のどの二つも、組み合わせごとに、どちらの向きにも重ならないか、重ねた理由を持つ。
余分に確かめることは繰り返しの費用の問題で、確かめないこととちがい品質保証の不備にはならないので、理由があれば重ねてよい。
重ねた手段が独立かどうかは問わない。重ねた理由が許すのは重ねることだけで、重ねる項目の手段が一番上より下なら、
一番上の手段で確かめる規則（`TestDesign.Ranked`）が、別に下りた理由（`TestDesign.descent`）を求める。 -/
def TestDesign.CheckedOnce (d : TestDesign) : Prop :=
  d.items.Pairwise fun i i' => ∀ x, Admits (¬i.Overlaps i' x ∧ ¬i'.Overlaps i x) (d.overlap x = some ·)

/-- 同じ組み合わせを照らす二つの項目は、どちらかがもう一方に重なる。どの二つの手段も、順位で比べられるため。 -/
theorem TestDesign.Item.overlaps_of_checks {t : TestDesign.Target} {i i' : TestDesign.Item t} {x : t.Case}
    {m m' : TestDesign.Method} (hc : i.Checks x m) (hc' : i'.Checks x m') : i.Overlaps i' x ∨ i'.Overlaps i x := by
  rcases TestDesign.Method.NoLower.total m m' with hm | hm
  · exact .inl ⟨m, m', hc, hc', hm⟩
  · exact .inr ⟨m', m, hc', hc, hm⟩

/-- 重ねた理由のない組み合わせは、どの二つの項目も重ねて照らさない。 -/
theorem TestDesign.CheckedOnce.single {d : TestDesign} (h : d.CheckedOnce) {x : d.target.Case}
    (hx : d.overlap x = none) :
    d.items.Pairwise fun i i' => ∀ m m', i.Checks x m → i'.Checks x m' → False := by
  refine List.Pairwise.imp (fun {i i'} hp m m' hc hc' => ?_) h
  rcases hp x with ⟨hn, hn'⟩ | ⟨_, reason⟩
  · exact (TestDesign.Item.overlaps_of_checks hc hc').elim hn hn'
  · simp [hx] at reason

/-- 重ねた理由があれば、手段や組み合わせの性質によらず、重ねてよい。照らす組み合わせのどれにも重ねた理由を持つ設計は、一度だけ確かめる規則を通る。 -/
theorem TestDesign.CheckedOnce.of_overlap {d : TestDesign}
    (h : ∀ i ∈ d.items, ∀ x m, i.Checks x m → ∃ j, d.overlap x = some j) : d.CheckedOnce := by
  refine List.Pairwise.imp_of_mem (fun {i i'} hi _ _ x => ?_) (List.pairwise_of_forall (R := fun _ _ => True) fun _ _ => trivial)
  by_cases ho : i.Overlaps i' x ∨ i'.Overlaps i x
  · obtain ⟨m, hc⟩ : ∃ m, i.Checks x m := by
      rcases ho with ⟨m, _, hc, _⟩ | ⟨_, m, _, hc, _⟩ <;> exact ⟨m, hc⟩
    exact .inr (h i hi x m hc)
  · exact .inl ⟨fun h' => ho (.inl h'), fun h' => ho (.inr h')⟩

/-- 取り返しのつかない組み合わせは e2e で確かめる（逸脱＋理由の段）。unit に下ろすと、振る舞いを観測しないまま論証の誤りを出しうるが、
出したあとでは戻せない。下ろすなら、下りた理由（`descent`）に、観測せずに出してよいことの論証（`TestDesign.Target.IrreversibleArgument`）を持つ。
下りた理由は組み合わせごとに一つなので、一番上の手段で確かめる規則（`TestDesign.Ranked`）が unit に求める部品からの論証と、同じ理由で論じる。 -/
def TestDesign.IrreversibleAtE2e (d : TestDesign) : Prop :=
  ∀ i ∈ d.items, ∀ x m, i.Checks x m → d.target.Irreversible x →
    Admits (m.scope = .e2e) (fun j => d.descent x = some j ∧ d.target.IrreversibleArgument x j)

/-- 下りた理由のない取り返しのつかない組み合わせは、e2e で確かめている。 -/
theorem TestDesign.IrreversibleAtE2e.e2e {d : TestDesign} (h : d.IrreversibleAtE2e)
    {i : TestDesign.Item d.target} (hi : i ∈ d.items) {x : d.target.Case} {m : TestDesign.Method} (hc : i.Checks x m)
    (hx : d.target.Irreversible x) (hd : d.descent x = none) : m.scope = .e2e := by
  rcases h i hi x m hc hx with he | ⟨_, reason, _⟩
  · exact he
  · simp [hd] at reason

/-- unit の項目が照らす取り返しのつかない組み合わせは、観測せずに出してよいことの論証を、下りた理由に持つ。 -/
theorem TestDesign.IrreversibleAtE2e.unit_argued {d : TestDesign} (h : d.IrreversibleAtE2e)
    {i : TestDesign.Item d.target} (hi : i ∈ d.items) {x : d.target.Case} (hc : i.Checks x .unit)
    (hx : d.target.Irreversible x) : ∃ j, d.descent x = some j ∧ d.target.IrreversibleArgument x j := by
  rcases h i hi x _ hc hx with he | reason
  · cases he
  · exact reason

/-- 一番上の手段で確かめ、取り返しのつかない組み合わせを e2e で確かめる設計で、取り返しのつかない組み合わせを unit で照らすなら、
下りた理由は一つで、部品からの論証と、観測せずに出してよいことの論証の両方を論じる。 -/
theorem TestDesign.IrreversibleAtE2e.unit_argued_both {d : TestDesign} (hr : d.Ranked) (h : d.IrreversibleAtE2e)
    {i : TestDesign.Item d.target} (hi : i ∈ d.items) {x : d.target.Case} (hc : i.Checks x .unit)
    (hx : d.target.Irreversible x) :
    ∃ j, d.descent x = some j ∧ d.target.PartsArgument x j ∧ d.target.IrreversibleArgument x j := by
  obtain ⟨j, hj, hp⟩ := hr.unit_argued hi hc
  obtain ⟨j', hj', hi'⟩ := h.unit_argued hi hc hx
  obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
  exact ⟨j, hj, hp, hi'⟩

/-- e2e の項目だけの設計は、下りた理由によらず、取り返しのつかない組み合わせを e2e で確かめる規則を通る。 -/
theorem TestDesign.IrreversibleAtE2e.of_e2e {d : TestDesign}
    (h : ∀ i ∈ d.items, ∀ x m, i.Checks x m → m.scope = .e2e) : d.IrreversibleAtE2e :=
  fun i hi x m hc _ => .inl (h i hi x m hc)

/-! ## 検算 -/

/-- 検算。検査項目がなくても、すべての組を省く理由があれば通る。 -/
example (t : TestDesign.Target) (j : Justification) :
    (TestDesign.mk t [] (fun _ => some j) (fun _ => none) (fun _ => none) (fun _ => none)).Covers :=
  fun _ => .inr ⟨j, rfl⟩

/-- 検算。組が一つでもあれば、項目も理由もない設計は通らない。 -/
example (b : Behavior) (x : b.Attempt) :
    ¬(TestDesign.mk (.behavior b) [] (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)).Covers := by
  intro h
  obtain ⟨i, hi, _⟩ := h.checked x rfl
  exact List.not_mem_nil hi

/-- 検算。受理する組をいくつ確かめても、試せる拒否を理由なく省いた設計は通らない。 -/
example (b : Behavior) (x : b.Attempt) (hx : ¬b.guard x.val.1 x.val.2)
    (xs : List b.guard.Case) :
    ¬(TestDesign.mk (.behavior b) [.check (xs.map b.accepted) (.e2e .ci) "受理だけ"]
      (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)).Covers := by
  intro h
  obtain ⟨i, hi, hc⟩ := h.checked x rfl
  obtain rfl := List.mem_singleton.mp hi
  obtain ⟨y, _, he⟩ := List.mem_map.mp (show x ∈ xs.map b.accepted from hc)
  subst x
  exact hx y.property

/-- 検算。別の手段で分担して全体を覆えば、省く理由はいらない。 -/
example (b : Behavior) (xs ys : List b.Attempt) (h : ∀ x, x ∈ xs ∨ x ∈ ys) :
    (TestDesign.mk (.behavior b)
      [.check xs (.e2e .ci) "CLI を起動して入力の水準を網羅する", .check ys (.e2e .ai) "端末の表示を AI が読む"]
      (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)).Covers := by
  intro x
  apply Or.inl
  rcases h x with hx | hy
  · exact ⟨_, .head _, hx⟩
  · exact ⟨_, .tail _ (.head _), hy⟩

/-- 検算。主体に目的だけを伝えて試す項目で、対のユースケースを覆える。 -/
example (u : UseCase) :
    (TestDesign.mk (.useCase u) [.trial u.subject u.goal rfl rfl "手順を自分で選べるかを見る"]
      (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)).Covers :=
  fun _ => .inl ⟨_, .head _, trivial⟩

/-- 検算。CI の e2e が届く組み合わせを CI の e2e で確かめる項目は、下りた理由がなくても一番上の手段で確かめている。 -/
example (t : TestDesign.Target) (xs : List t.Case) (o : t.Case → Option Justification)
    (hr : ∀ x ∈ xs, t.Reaches x (.e2e .ci)) :
    (TestDesign.mk t [.check xs (.e2e .ci) "CLI を起動して照らす"] o (fun _ => none) (fun _ => none) (fun _ => none)).Ranked := by
  intro i hi x m hc
  simp only [List.mem_singleton] at hi
  subst hi
  obtain ⟨hx, rfl⟩ := hc
  exact .inl ⟨rfl, TestDesign.Target.highest_e2e_ci (hr x hx)⟩

/-- 検算。CI の e2e が届かない組み合わせは、下りた理由を添えても CI の e2e では通らない。 -/
example (t : TestDesign.Target) (x : t.Case) (hx : ¬t.Reaches x (.e2e .ci)) (o desc : t.Case → Option Justification) :
    ¬(TestDesign.mk t [.check [x] (.e2e .ci) "CLI を起動して照らす"] o desc (fun _ => none) (fun _ => none)).Ranked :=
  fun h => hx (h.reaches (.head _) ⟨.head _, rfl⟩)

/-- 検算。unit の項目は、下りた理由がなければ通らない。 -/
example (t : TestDesign.Target) (x : t.Case) (o : t.Case → Option Justification) :
    ¬(TestDesign.mk t [.check [x] .unit "部品を確かめる"] o (fun _ => none) (fun _ => none) (fun _ => none)).Ranked := by
  intro h
  rcases h _ (.head _) x .unit ⟨.head _, rfl⟩ with ⟨he, _⟩ | ⟨_, reason, _⟩
  · cases he
  · cases reason

/-- 検算。同じ組み合わせを CI の e2e と CI の unit で重ねて照らすと、重ねた理由がなければ通らない。 -/
example (t : TestDesign.Target) (x : t.Case) (o d : t.Case → Option Justification) :
    ¬(TestDesign.mk t [.check [x] (.e2e .ci) "CLI を起動して照らす", .check [x] .unit "部品を確かめる"] o d (fun _ => none)
      (fun _ => none)).CheckedOnce := by
  intro h
  have hp := List.pairwise_cons.mp h
  rcases hp.1 _ (.head _) x with ⟨hn, _⟩ | ⟨_, reason⟩
  · exact hn ⟨_, _, ⟨.head _, rfl⟩, ⟨.head _, rfl⟩, (TestDesign.Method.e2e_above_unit .ci).1⟩
  · cases reason

/-- 検算。同じ組み合わせを CI の e2e と CI の unit で重ねて照らしても、重ねた理由があれば通る。 -/
example (t : TestDesign.Target) (x : t.Case) (o d : t.Case → Option Justification) (j : Justification) :
    (TestDesign.mk t [.check [x] (.e2e .ci) "CLI を起動して照らす", .check [x] .unit "部品を確かめる"] o d
      (fun _ => some j) (fun _ => none)).CheckedOnce :=
  TestDesign.CheckedOnce.of_overlap fun _ _ _ _ _ => ⟨j, rfl⟩

/-- 検算。同じ組み合わせを CI の e2e と人の e2e で重ねて照らしても、重ねた理由があれば、一度だけ確かめる規則も、
取り返しのつかない組み合わせを e2e で確かめる規則も通る。後者が通るのは両方の項目が e2e だからで、組み合わせが取り返しのつかないかによらない
（取り返しのつかない組み合わせでも通る）。人の e2e は CI の e2e より下なので、一番上の手段で確かめる規則には別に下りた理由が要る。 -/
example (t : TestDesign.Target) (x : t.Case) (o d : t.Case → Option Justification) (j : Justification) :
    let td := TestDesign.mk t [.check [x] (.e2e .ci) "CLI を起動して照らす", .check [x] (.e2e .human) "人が操作して照らす"] o d
      (fun _ => some j) (fun _ => none)
    td.CheckedOnce ∧ td.IrreversibleAtE2e := by
  refine ⟨TestDesign.CheckedOnce.of_overlap fun _ _ _ _ _ => ⟨j, rfl⟩, TestDesign.IrreversibleAtE2e.of_e2e fun i hi x' m hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> (obtain ⟨_, rfl⟩ := hc; rfl)

/-- 検算。取り返しのつかない組み合わせを unit に下ろすと、下りた理由がなければ通らない。 -/
example (t : TestDesign.Target) (x : t.Case) (hx : t.Irreversible x) (o : t.Case → Option Justification) :
    ¬(TestDesign.mk t [.check [x] .unit "部品を確かめる"] o (fun _ => none) (fun _ => none) (fun _ => none)).IrreversibleAtE2e :=
  fun h => nomatch h.e2e (.head _) ⟨.head _, rfl⟩ hx rfl

/-- 検算。取り返しのつかない組み合わせは、下りた理由が部品からの論証だけで、観測せずに出してよいことを論じていなければ、
一番上の手段で確かめる規則は通っても、unit に下ろせない。 -/
example (t : TestDesign.Target) (x : t.Case) (hx : t.Irreversible x)
    (o : t.Case → Option Justification) (j : Justification)
    (hr : t.Reaches x .unit) (hp : t.PartsArgument x j) (hn : ¬t.IrreversibleArgument x j) :
    let td := TestDesign.mk t [.check [x] .unit "部品を確かめる"] o (fun _ => some j) (fun _ => none) (fun _ => none)
    td.Ranked ∧ ¬td.IrreversibleAtE2e := by
  refine ⟨fun i hi x' m hc => ?_, fun h => ?_⟩
  · simp only [List.mem_singleton] at hi
    subst hi
    obtain ⟨hx', rfl⟩ := hc
    rw [List.mem_singleton.mp hx']
    exact .inr ⟨j, rfl, hr, fun _ => hp⟩
  · obtain ⟨_, hj, hi⟩ := h.unit_argued (.head _) ⟨.head _, rfl⟩ hx
    cases hj
    exact hn hi

/-- 検算。取り返しのつかない組み合わせも、下りた理由が部品からの論証と、観測せずに出してよいことの論証の両方を論じれば、
unit が届くなら unit に下ろしてよい。 -/
example (t : TestDesign.Target) (x : t.Case) (o : t.Case → Option Justification) (j : Justification)
    (hr : t.Reaches x .unit) (hp : t.PartsArgument x j) (hi : t.IrreversibleArgument x j) :
    let td := TestDesign.mk t [.check [x] .unit "部品を確かめる"] o (fun _ => some j) (fun _ => none) (fun _ => none)
    td.Ranked ∧ td.IrreversibleAtE2e := by
  refine ⟨fun i hi' x' m hc => ?_, fun i hi' x' m hc _ => ?_⟩
  · simp only [List.mem_singleton] at hi'
    subst hi'
    obtain ⟨hx', rfl⟩ := hc
    rw [List.mem_singleton.mp hx']
    exact .inr ⟨j, rfl, hr, fun _ => hp⟩
  · simp only [List.mem_singleton] at hi'
    subst hi'
    obtain ⟨hx', rfl⟩ := hc
    rw [List.mem_singleton.mp hx']
    exact .inr ⟨j, rfl, hi⟩

end Knowledge.Development
