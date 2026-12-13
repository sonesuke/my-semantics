import Knowledge.Development.Actor.Model
import Knowledge.Development.Behavior.Model

/-! # ユースケースのモデル

ユースケースは、使い方を表す。具体的な状態（水準の列）を受け取り、振る舞いを、それぞれ引数を渡して順に当てていく（畳み込む）。
y = f1 (f2 (f3 x)) の x が始まりの状態、f3・f2・f1 が振る舞いの列、y が期待値（終わりの状態）である。
振る舞いはシステムが何をするかを、ユースケースはそれをどう使うかを表す。主な流れの順番は、振る舞いの列として断面に残る。 -/

namespace Knowledge.Development

/-- 操作ができる。因子 `fs` の状態 `c` で、引数 `x` を渡して、振る舞い `b` の操作ができる。振る舞いの因子が `fs` で、
状態と引数の組がガードを満たす。 -/
def Behavior.Allows (b : Behavior) (x : Factor.Case b.params) {fs : List Factor} (c : Factor.Case fs) : Prop :=
  ∃ h : b.factors = fs, b.guard (h ▸ c) x

open Classical in
/-- 振る舞いの期待値を、因子 `fs` の状態に、引数 `x` を渡して当てる。操作ができれば（因子が合い、ガードを満たせば）、
期待値（操作のあとの状態）を返す。できない組では、状態を変えない（ユースケースは、操作ができる道筋だけを通る。`UseCase.Walks`）。 -/
noncomputable def Behavior.apply (b : Behavior) (x : Factor.Case b.params) {fs : List Factor} (c : Factor.Case fs) :
    Factor.Case fs :=
  if h : b.factors = fs then
    if g : b.guard (h ▸ c) x then h ▸ b.expected ⟨(h ▸ c, x), g⟩ else c
  else c

/-- ガードを満たせば、当てた結果は期待値である。 -/
theorem Behavior.apply_of_guard (b : Behavior) {x : Factor.Case b.params} {c : Factor.Case b.factors}
    (g : b.guard c x) : b.apply x c = b.expected ⟨(c, x), g⟩ := by
  simp [Behavior.apply, g]

/-- ユースケースの一歩。列で当てる振る舞いと、そのとき操作に渡した引数。
引数は状態と違い、当てるたびに外から渡されるので、振る舞いではなく、列の一歩ごとに持つ。 -/
structure UseCase.Step where
  behavior : Behavior                 -- 当てる振る舞い
  arg : Factor.Case behavior.params   -- 渡した引数

/-- 一歩を状態に当てる。振る舞いの期待値を、渡した引数で当てる。 -/
noncomputable def UseCase.Step.apply (st : UseCase.Step) {fs : List Factor} (c : Factor.Case fs) : Factor.Case fs :=
  st.behavior.apply st.arg c

/-- 道筋をたどれる。状態 `s` から、一歩の列 `l` の期待値を順に当てるとき、どの一歩でも、その操作ができる（ガードを満たす）。 -/
def UseCase.WalksFrom {fs : List Factor} : List UseCase.Step → Factor.Case fs → Prop
  | [], _ => True
  | st :: l, s => st.behavior.Allows st.arg s ∧ UseCase.WalksFrom l (st.apply s)

/-- ユースケース。使い方を表す。始まりの状態に、振る舞いの列を、それぞれ引数を渡して順に当てていき、期待値（終わりの状態）に着く。
振る舞いと違い、因子と引数を変数のまま扱わず、具体的な水準の列から始まり、一歩ごとに具体的な引数を渡す。
列のどの振る舞いも、ユースケースと同じ因子の上の操作である。
使い方を表すので、使う者（主体）がいる。主体は、列の操作を当てる者で、アクターの値であり、ユースケースの起点として語られる（「john が」）。
主体は、因子の水準である必要はない。システムは、主体が誰かを、主体が操作に渡した水準を通してしか知らない。
システムが主体を知るときは、因子の水準とアクターの値との対応で表す（`Actor.Known`）。 -/
structure UseCase where
  subject : Actor.Value                                    -- 主体（列の操作を当てる者。アクターの値）
  factors : List Factor                                    -- 因子
  start : Factor.Case factors                              -- 始まりの状態
  steps : List UseCase.Step                                -- 列（当てる順に、振る舞いと渡した引数）
  expected : Factor.Case factors                           -- 期待値（終わりの状態）
  fits : ∀ st ∈ steps, st.behavior.factors = factors       -- 列のどの振る舞いも、同じ因子の上の操作

/-! ## システムがアクターの値を知る

アクターは因子ではないが、システムがそれが誰かを知り、それで振る舞いが変わるときは、因子の水準がアクターの値を表す
（ログインで「ログイン中の人 = john」になる）。そのときも、値を水準として書き直さず、因子の水準と値との対応で表す。
値は一度だけ（アクターの値として）書き、水準は対応で値に結ぶので、同じ値を二通りに書かずに済む。 -/

/-- 値を知る因子。因子 `factor` の水準のいくつかが、アクター `actor` の値を表す（「ログイン中の人」の水準 john は、利用者の john を表す）。
どの水準も値を表すとは限らない（「ログイン中の人 = なし」）。値を表す水準は、値ごとに高々一つで（`level` が関数）、
一つの水準が二つの値を表すこともない（`level_inj`）。 -/
structure Actor.Known where
  actor : Actor                                                          -- 誰を知るか
  factor : Factor                                                        -- 知っていることを持つ因子
  level : actor → Option Level                                           -- 値を表す水準（表す水準がなければ none）
  level_mem : ∀ m l, level m = some l → l ∈ factor.levels                -- 値を表すのは、因子の水準
  level_inj : ∀ m m' l, level m = some l → level m' = some l → m = m'   -- 一つの水準は、一つの値だけを表す

/-- 水準 `l` が、値 `m` を表す。 -/
def Actor.Known.Represents (k : Actor.Known) (l : Level) (m : k.actor) : Prop :=
  k.level m = some l

/-- 値を表す水準は、因子の水準である。 -/
theorem Actor.Known.Represents.mem {k : Actor.Known} {l : Level} {m : k.actor} (h : k.Represents l m) :
    l ∈ k.factor.levels :=
  k.level_mem m l h

/-- 値を表す水準は、一つしかない。同じ値を、二つの水準で書くことはない。 -/
theorem Actor.Known.Represents.level_eq {k : Actor.Known} {l l' : Level} {m : k.actor}
    (h : k.Represents l m) (h' : k.Represents l' m) : l = l' :=
  Option.some.inj (h.symm.trans h')

/-- 水準が表す値は、一つしかない。システムは、水準から値が誰かを知れる。 -/
theorem Actor.Known.Represents.member_eq {k : Actor.Known} {l : Level} {m m' : k.actor}
    (h : k.Represents l m) (h' : k.Represents l m') : m = m' :=
  k.level_inj m m' l h h'

/-- ユースケースの主体を知る。ユースケース `u` の期待値（終わりの状態）で、因子が水準 `l` をとり、その水準が主体を表す
（ログインの主な流れは、終わりに「ログイン中の人 = john」になり、その水準が主体の john を表す）。
因子 `k.factor` がユースケースの因子の `i` 番目にあるとして、その位置の水準を見る。主体は、知る対応のアクターの値である。 -/
def UseCase.KnowsSubject (u : UseCase) (k : Actor.Known) (i : Nat) (l : Level) : Prop :=
  u.factors[i]? = some k.factor ∧ u.expected.1[i]? = some l ∧ ∃ m : k.actor, k.Represents l m ∧ u.subject = ⟨k.actor, m⟩

/-- 終わりの状態の同じ水準で主体を知る二つのユースケースは、主体が同じ。システムが知った主体は、水準から一つに決まる。 -/
theorem UseCase.KnowsSubject.subject_eq {u v : UseCase} {k : Actor.Known} {i j : Nat} {l : Level}
    (hu : u.KnowsSubject k i l) (hv : v.KnowsSubject k j l) : u.subject = v.subject := by
  obtain ⟨_, _, m, hm, hu⟩ := hu
  obtain ⟨_, _, m', hm', hv⟩ := hv
  rw [hu, hv, hm.member_eq hm']

/-- 主体を知るユースケースの主体は、知る対応のアクターの値である。 -/
theorem UseCase.KnowsSubject.subject_actor {u : UseCase} {k : Actor.Known} {i : Nat} {l : Level}
    (h : u.KnowsSubject k i l) : u.subject.actor = k.actor := by
  obtain ⟨_, _, _, _, hu⟩ := h
  rw [hu]

/-- 振る舞いの列。列の一歩ごとの振る舞いを、当てる順に並べる。 -/
def UseCase.behaviors (u : UseCase) : List Behavior :=
  u.steps.map (·.behavior)

/-- 期待される畳み込み。始まりの状態に、列の振る舞いの期待値を、渡した引数で順に当てた状態。 -/
noncomputable def UseCase.planned (u : UseCase) : Factor.Case u.factors :=
  u.steps.foldl (fun s st => st.apply s) u.start

/-- ユースケースが道筋をたどれる。始まりの状態から、列の期待値を順に当てる道筋で、どの一歩もガードを満たす。 -/
def UseCase.Walks (u : UseCase) : Prop :=
  UseCase.WalksFrom u.steps u.start

/-- 振る舞いと噛み合う。列の振る舞いの期待値を順に当てる道筋で、どの一歩も操作ができ、ユースケースの期待値に着く。
ガードの外の操作を通ると、仕様が「できない」と言う操作を使うことになる。ユースケースの期待値と、振る舞いの期待値が食い違うと、
仕様が二通りの終わりの状態を言うことになる。 -/
def UseCase.Coherent (u : UseCase) : Prop :=
  u.Walks ∧ u.planned = u.expected

/-! ## 初期状態から着ける状態

初期状態から、どの操作をどう当てても着けない状態がある。その状態をガードに含めると、照合する組に入り、確かめるか、
確かめない理由を書くことになる。ガードは仕様の書き手が決めるので、着けない状態をガードの外に出せる。出しても、着ける状態は変わらず
（`Behavior.reachable_restrict`）、初期状態から始まるユースケースは噛み合ったまま（`UseCase.coherent_restrict`）である。
初期状態は、仕様の書き手が述語として与える。 -/

/-- ガードを絞る。ガードに、状態についての条件 `P` を足す。期待値は、もとの振る舞いのままにする。
初期状態から着けない状態（`Behavior.Reachable`）をガードの外に出すのに使う。 -/
def Behavior.restrict (b : Behavior) (P : Factor.Case b.factors → Prop) : Behavior where
  name := b.name
  factors := b.factors
  params := b.params
  guard c x := b.guard c x ∧ P c
  expected x := b.expected ⟨x.1, x.2.1⟩

/-- 着ける。初期状態 `init` から、振る舞いの並び `bs` の操作を、ガードを満たす組で順に当てて着ける状態。 -/
inductive Behavior.Reachable (bs : List Behavior) {fs : List Factor} (init : Factor.Case fs → Prop) :
    Factor.Case fs → Prop
  | start {c : Factor.Case fs} : init c → Behavior.Reachable bs init c                  -- 初期状態は着ける
  | step {c : Factor.Case fs} (b : Behavior) (x : Factor.Case b.params) : b ∈ bs →
      Behavior.Reachable bs init c → b.Allows x c → Behavior.Reachable bs init (b.apply x c)
                                                                                         -- 着ける状態でできる操作の期待値も着ける

/-- 着ける状態に絞る。振る舞い `b` のガードを、初期状態 `init` から振る舞いの並び `bs` で着ける状態に絞る。
因子が `fs` でない振る舞いには、条件をかけない。 -/
abbrev Behavior.restrictTo (bs : List Behavior) {fs : List Factor} (init : Factor.Case fs → Prop) (b : Behavior) : Behavior :=
  b.restrict fun c => ∀ h : b.factors = fs, Behavior.Reachable bs init (h ▸ c)

/-- ガードを絞った振る舞いで操作ができれば、もとの振る舞いでもできる。 -/
theorem Behavior.allows_of_allows_restrict {b : Behavior} {P : Factor.Case b.factors → Prop} {x : Factor.Case b.params}
    {fs : List Factor} {c : Factor.Case fs} (h : (b.restrict P).Allows x c) : b.Allows x c := by
  obtain ⟨hf, g⟩ := h
  exact ⟨hf, g.1⟩

/-- ガードを絞った振る舞いでも、操作ができる組では、当てた結果はもとの振る舞いと同じ。 -/
theorem Behavior.apply_restrict {b : Behavior} {P : Factor.Case b.factors → Prop} {x : Factor.Case b.params}
    {fs : List Factor} {c : Factor.Case fs} (h : (b.restrict P).Allows x c) : (b.restrict P).apply x c = b.apply x c := by
  obtain ⟨hf, g⟩ := h
  subst hf
  have g' : b.guard c x ∧ P c := g
  exact (Behavior.apply_of_guard (b.restrict P) (c := c) g').trans (Behavior.apply_of_guard b (c := c) g'.1).symm

/-- 着ける状態で、もとの振る舞いで操作ができれば、着ける状態に絞った振る舞いでもできる。 -/
theorem Behavior.allows_restrictTo {bs : List Behavior} {fs : List Factor} {init : Factor.Case fs → Prop} {b : Behavior}
    {x : Factor.Case b.params} {c : Factor.Case fs} (hr : Behavior.Reachable bs init c) (h : b.Allows x c) :
    (b.restrictTo bs init).Allows x c := by
  obtain ⟨hf, g⟩ := h
  subst hf
  exact ⟨rfl, g, fun _ => hr⟩

/-- どの振る舞いのガードを着ける状態に絞っても、着ける状態は変わらない。着けない状態をガードの外に出しても、どこへ行けるかは変わらない。 -/
theorem Behavior.reachable_restrict (bs : List Behavior) {fs : List Factor} (init : Factor.Case fs → Prop)
    (c : Factor.Case fs) :
    Behavior.Reachable (bs.map (Behavior.restrictTo bs init)) init c ↔ Behavior.Reachable bs init c := by
  constructor
  · intro h
    induction h with
    | start hi => exact .start hi
    | step b' x hb hr ha ih =>
      obtain ⟨b, hb0, rfl⟩ := List.mem_map.mp hb
      rw [Behavior.apply_restrict ha]
      exact .step b x hb0 ih (Behavior.allows_of_allows_restrict ha)
  · intro h
    induction h with
    | start hi => exact .start hi
    | step b x hb hr ha ih =>
      have ha' := Behavior.allows_restrictTo hr ha
      have := Behavior.Reachable.step (b.restrictTo bs init) x (List.mem_map_of_mem hb) ih ha'
      rwa [Behavior.apply_restrict ha'] at this

/-- 着ける状態に絞ったユースケース。列のどの振る舞いも、着ける状態に絞ったものに替える。 -/
def UseCase.restrictTo (u : UseCase) (bs : List Behavior) (init : Factor.Case u.factors → Prop) : UseCase where
  subject := u.subject
  factors := u.factors
  start := u.start
  steps := u.steps.map fun st => ⟨st.behavior.restrictTo bs init, st.arg⟩
  expected := u.expected
  fits st h := by
    obtain ⟨st', h', rfl⟩ := List.mem_map.mp h
    exact u.fits st' h'

/-- 着ける状態から始まり、列の振る舞いが `bs` にあれば、道筋をたどれる列は、着ける状態に絞っても、たどれて、同じ状態に着く。 -/
theorem UseCase.walksFrom_restrict {bs : List Behavior} {fs : List Factor} {init : Factor.Case fs → Prop} :
    ∀ (l : List UseCase.Step) (s : Factor.Case fs), (∀ st ∈ l, st.behavior ∈ bs) → Behavior.Reachable bs init s →
      UseCase.WalksFrom l s →
      UseCase.WalksFrom (l.map fun st => ⟨st.behavior.restrictTo bs init, st.arg⟩) s ∧
        (l.map fun st => (⟨st.behavior.restrictTo bs init, st.arg⟩ : UseCase.Step)).foldl (fun s st => st.apply s) s =
          l.foldl (fun s st => st.apply s) s
  | [], _, _, _, _ => ⟨trivial, rfl⟩
  | st :: l, s, hb, hr, ⟨ha, hw⟩ => by
      have ha' := Behavior.allows_restrictTo (b := st.behavior) hr ha
      have he : (st.behavior.restrictTo bs init).apply st.arg s = st.apply s := by
        exact Behavior.apply_restrict ha'
      have hr' : Behavior.Reachable bs init (st.apply s) :=
        .step st.behavior st.arg (hb st List.mem_cons_self) hr ha
      obtain ⟨hw', hf⟩ := UseCase.walksFrom_restrict l (st.apply s)
        (fun st' h => hb st' (List.mem_cons_of_mem _ h)) hr' hw
      refine ⟨⟨ha', ?_⟩, ?_⟩
      · show UseCase.WalksFrom _ ((st.behavior.restrictTo bs init).apply st.arg s)
        rw [he]; exact hw'
      · simp only [List.map_cons, List.foldl_cons]
        show List.foldl _ ((st.behavior.restrictTo bs init).apply st.arg s) _ = _
        rw [he]; exact hf

/-- 初期状態から始まり、列の振る舞いが `bs` にある、噛み合うユースケースは、列の振る舞いのガードを着ける状態に絞っても、噛み合ったまま。
初期状態から着けない状態をガードの外に出しても、ユースケースの道筋は失われない。 -/
theorem UseCase.coherent_restrict {u : UseCase} {bs : List Behavior} {init : Factor.Case u.factors → Prop}
    (hc : u.Coherent) (hi : init u.start) (hb : ∀ b ∈ u.behaviors, b ∈ bs) : (u.restrictTo bs init).Coherent := by
  obtain ⟨hw, hf⟩ := UseCase.walksFrom_restrict (init := init) u.steps u.start
    (fun st h => hb st.behavior (List.mem_map.mpr ⟨st, h, rfl⟩)) (.start hi) hc.1
  exact ⟨hw, hf.trans hc.2⟩

end Knowledge.Development
