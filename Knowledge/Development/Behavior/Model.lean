import Knowledge.Documentation.Model

/-! # 振る舞いのモデル

因子と水準から、状態と引数の組み合わせを作り、期待される振る舞い（`Behavior`）と、その組み合わせの一覧を定める。
あとに、振る舞いの並びの変化（`Behavior.changes`）と、期待される振る舞いのドキュメントを定める。 -/

namespace Knowledge.Development

/-- 水準の中身。因子がとりうる値。 -/
opaque Level.impl : NonemptyType

/-- 水準。因子がとる具体的な値（「ログイン済み」「未ログイン」など）。 -/
abbrev Level : Type := Level.impl.type

instance : Nonempty Level := Level.impl.property

/-- 因子。状態を形づくる変数で、とりうる水準を持つ。名前で区別する。 -/
structure Factor where
  name : String         -- 名前
  levels : List Level   -- とりうる水準

/-- 水準の並びが、因子の並びに合う。因子ごとに、その因子のとりうる水準が、同じ順に一つずつある。 -/
def Factor.Fits : List Factor → List Level → Prop
  | [], [] => True
  | f :: fs, l :: ls => l ∈ f.levels ∧ Factor.Fits fs ls
  | _, _ => False

/-- 組み合わせ（状態）。因子ごとに、その因子のとりうる水準を一つ選んで並べたもの（水準の列）。 -/
abbrev Factor.Case (fs : List Factor) : Type :=
  {ls : List Level // Factor.Fits fs ls}

/-- 組み合わせの一覧。因子ごとの水準を掛け合わせて、組み合わせ（状態）を並べる。状態と引数の組み合わせ（`Behavior.cases`）は、これを掛け合わせて作る。 -/
def Factor.cases : (fs : List Factor) → List (Factor.Case fs)
  | [] => [⟨[], trivial⟩]
  | f :: fs => f.levels.attach.flatMap fun l => (Factor.cases fs).map fun c => ⟨l.1 :: c.1, l.2, c.2⟩

/-- どの組み合わせも、組み合わせの一覧にある。一覧の組み合わせをすべて確かめれば、どの組み合わせも確かめたことになる。 -/
theorem Factor.mem_cases : ∀ (fs : List Factor) (c : Factor.Case fs), c ∈ Factor.cases fs
  | [], ⟨[], _⟩ => List.mem_singleton.mpr rfl
  | [], ⟨_ :: _, h⟩ => h.elim
  | _ :: _, ⟨[], h⟩ => h.elim
  | f :: fs, ⟨l :: ls, ⟨hl, hs⟩⟩ => by
      rw [Factor.cases, List.mem_flatMap]
      exact ⟨⟨l, hl⟩, List.mem_attach _ _, List.mem_map.mpr ⟨⟨ls, hs⟩, Factor.mem_cases fs ⟨ls, hs⟩, rfl⟩⟩

/-- 期待される振る舞い。成果物が何をするか。振る舞いは操作で、状態と、操作が受け取る値（引数）をとり、新たな状態を返す。
期待値は、振る舞いが返すことが意図された新たな状態で、とった状態と同じ因子の状態である。結果を因子と別の型で持たないので、
返した状態を、そのまま次の振る舞いの引数にできる。
操作には、できる状態と引数の組と、できない組がある（ログイン画面の「送る」は、ログイン画面が出ているときにしかできない）。
そこで、振る舞いは、操作ができる組の前提（ガード、`guard`）を持ち、期待値は前提を満たす組についてだけ持つ。
できない組にも期待値を書かせると、意味のない行が仕様に入るので、前提の外の組には、期待値を書く場所を型で置かない。
前提は状態と引数の組にかかる。状態だけの前提（ログイン画面が出ている）は、引数によらない前提である。
どの組でもできる振る舞いの前提は、いつも成り立つ。
引数は、状態と違い、操作を当てるたびに外から渡される値（入れる ID など）で、新たな状態には残らない。引数の因子（`params`）で、
とりうる値を水準として持つので、状態と同じく、組み合わせを掛け合わせて網羅できる。引数を操作の名前に入れて書くと、
渡す値が変わるたびに別の振る舞いになるので、状態と分けて持つ。引数をとらない振る舞いは、引数の因子を持たない（`params = []`）。
操作は名前で区別する（「送る」など）。同じ因子の上でも、操作が違えば別の振る舞いである。並びの中で名前が重ならないことは、
並びの条件（`Behavior.NamesDistinct`）で定める。
一つの振る舞いは複数の実装の協調で実現されるので、実装全体を相手にする（`Implementation.observe`）。 -/
structure Behavior where
  name : String                                                                  -- 操作の名前
  factors : List Factor                                                          -- 因子（状態）
  params : List Factor                                                           -- 引数の因子（操作が受け取る値）
  guard : Factor.Case factors → Factor.Case params → Prop                        -- 前提（操作ができる状態と引数の組）
  expected : (c : Factor.Case factors) → (x : Factor.Case params) → guard c x →
    Factor.Case factors                                                          -- 前提を満たす組ごとの期待値（意図された新たな状態）

/-- 振る舞いの組み合わせ。前提を満たす、とる状態と、操作が受け取る値（引数）の組。照合と検証は、この組一つずつを確かめる。
前提の外の組は、操作ができないので、期待値を持たず、照合する組にも、確かめない理由を書く組にも現れない。 -/
abbrev Behavior.Case (b : Behavior) : Type :=
  {x : Factor.Case b.factors × Factor.Case b.params // b.guard x.1 x.2}

open Classical in
/-- 振る舞いの組み合わせの一覧。状態の組み合わせの一覧と、引数の組み合わせの一覧を掛け合わせ、前提を満たす組を残す。 -/
noncomputable def Behavior.cases (b : Behavior) : List b.Case :=
  ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x)).filterMap
    fun p => if h : b.guard p.1 p.2 then some ⟨p, h⟩ else none

/-- どの組も、振る舞いの組み合わせの一覧にある。一覧の組をすべて確かめれば、前提を満たすどの状態と引数の組も確かめたことになる。 -/
theorem Behavior.mem_cases (b : Behavior) (x : b.Case) : x ∈ b.cases := by
  refine List.mem_filterMap.mpr ⟨x.1, List.mem_flatMap.mpr ⟨x.1.1, Factor.mem_cases _ _,
    List.mem_map.mpr ⟨x.1.2, Factor.mem_cases _ _, rfl⟩⟩, ?_⟩
  simp [x.2]

/-- 組に当てた期待値。組の状態に、組の引数を渡して、意図された新たな状態。組は前提を満たすので、期待値がある。 -/
def Behavior.expect (b : Behavior) (x : b.Case) : Factor.Case b.factors :=
  b.expected x.1.1 x.1.2 x.2

/-- 前提を絞る。前提に、状態についての条件 `P` を足す。期待値は、もとの振る舞いのままにする。
初期状態から着けない状態（`Behavior.Reachable`）を前提の外に出すのに使う。 -/
def Behavior.restrict (b : Behavior) (P : Factor.Case b.factors → Prop) : Behavior where
  name := b.name
  factors := b.factors
  params := b.params
  guard c x := b.guard c x ∧ P c
  expected c x h := b.expected c x h.1

open Classical in
/-- 振る舞いの組み合わせの一覧から状態と引数の組を取り出すと、掛け合わせた組のうち、前提を満たす組を順に並べたものになる。 -/
theorem Behavior.cases_map_val (b : Behavior) :
    b.cases.map (·.1) = ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x)).filter
      fun p => decide (b.guard p.1 p.2) := by
  unfold Behavior.cases
  generalize ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x)) = l
  induction l with
  | nil => rfl
  | cons p l ih => by_cases h : b.guard p.1 p.2 <;> simp_all

open Classical in
/-- 前提を絞った振る舞いの組み合わせの一覧は、もとの振る舞いの組み合わせの一覧に、順を保って入る。
前提の外の組は照合されないので、前提を狭く書けば、確かめる組はただ減る。 -/
theorem Behavior.cases_restrict (b : Behavior) (P : Factor.Case b.factors → Prop) :
    ((b.restrict P).cases.map (·.1)).Sublist (b.cases.map (·.1)) := by
  have h2 : b.cases.map (·.1) = _ := Behavior.cases_map_val b
  rw [Behavior.cases_map_val (b.restrict P)]
  erw [h2]
  show (List.filter (fun p : Factor.Case b.factors × Factor.Case b.params => decide ((b.restrict P).guard p.1 p.2))
    ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x))).Sublist _
  generalize ((Factor.cases b.factors).flatMap fun c => (Factor.cases b.params).map fun x => (c, x)) = l
  induction l with
  | nil => exact List.Sublist.slnil
  | cons p l ih =>
    by_cases h : b.guard p.1 p.2 <;> by_cases hp : P p.1 <;>
      simp [Behavior.restrict, h, hp] <;> first | exact ih | exact ih.cons _ | exact ih.cons_cons _

/-- 前提を絞った振る舞いの組み合わせは、もとの振る舞いの組み合わせより多くならない。 -/
theorem Behavior.cases_restrict_length (b : Behavior) (P : Factor.Case b.factors → Prop) :
    (b.restrict P).cases.length ≤ b.cases.length := by
  have := (b.cases_restrict P).length_le
  rw [List.length_map] at this
  exact Nat.le_trans this (Nat.le_of_eq (List.length_map _))

/-- 振る舞いの抽象度。大きいほど抽象的。事実の抽象度（`Fact.level`）と同じ物差しで測る。 -/
opaque Behavior.level : Behavior → Nat

/-! ## 外から見える振る舞いの変化

外から見える振る舞いの変化は、本番に出ると、利用者の操作やデータが残るので戻せない。割り方の取り返しのつかなさ（外の巻き込み）は、
これを数えて見込む。 -/

/-- 外から見える。振る舞いが、成果物の外の利用者から観測できる。どの振る舞いが外から見えるかは、人が判定する。
内部の振る舞い（層で割った子が加える、実装に近い高さのもの）は、外から見えないことがある。 -/
opaque Behavior.Exposed : Behavior → Prop

/-- 振る舞いの変化。操作の名前で前後を対応づけ、加える・除く・変えるに分ける。
前提が変わるのも、振る舞いを変えること（`modify`）である（`Behavior.changes_replace`）。前提を狭めれば確かめる組はただ減る
（`Behavior.cases_restrict`）ので、前提の変化を数えないと、確かめる組を減らす変化が、変化として見えなくなる。
外から見える振る舞いの前提を変えれば、外から見える変化として数えられる（`Behavior.changes_replace_exposed`）。 -/
inductive Behavior.Change where
  | add (b : Behavior)              -- 加える（前に同じ名前の振る舞いがない）
  | remove (b : Behavior)           -- 除く（後に同じ名前の振る舞いがない）
  | modify (old new : Behavior)     -- 変える（同じ名前の振る舞いの前提か期待値か因子か引数の因子が変わる）

/-- 変化の名前。変化した振る舞いの、操作の名前。変える（`modify`）では、後の振る舞いの名前で、前の振る舞いと同じ名前である。 -/
def Behavior.Change.name : Behavior.Change → String
  | .add b => b.name
  | .remove b => b.name
  | .modify _ new => new.name

/-- 外から見える変化。変化の前か後の振る舞いが、外から見える。 -/
def Behavior.Change.Exposed : Behavior.Change → Prop
  | .add b => b.Exposed
  | .remove b => b.Exposed
  | .modify old new => old.Exposed ∨ new.Exposed

open Classical in
/-- 振る舞いの並び `before` から `after` への変化。`after` にだけある振る舞いは、`before` にだけある同じ名前の振る舞いがあれば
それを変えたもの、なければ加えたもの。`before` にだけある振る舞いで、`after` にだけある同じ名前の振る舞いがないものは、除いたもの。 -/
noncomputable def Behavior.changes (before after : List Behavior) : List Behavior.Change :=
  let gone := before.filter fun b => decide (b ∉ after)
  let fresh := after.filter fun b => decide (b ∉ before)
  (fresh.map fun b => match gone.find? (fun o => decide (o.name = b.name)) with
    | some o => .modify o b
    | none => .add b) ++
  ((gone.filter fun o => decide ¬∃ b ∈ fresh, b.name = o.name).map .remove)

/-- 振る舞いの並びが変わらなければ、変化はない。 -/
theorem Behavior.changes_self (l : List Behavior) : Behavior.changes l l = [] := by
  simp [Behavior.changes]

/-- 振る舞いの並びの名前が重ならない。変化は名前で前後を対応づける（`Behavior.changes`）ので、同じ名前の振る舞いが二つあると、
どれをどれに対応づけるかが定まらない。 -/
def Behavior.NamesDistinct (bs : List Behavior) : Prop :=
  (bs.map (·.name)).Nodup

/-- 名前が重ならない並びどうしでは、変化は、名前ごとに高々一つである。一つの操作が、加えて除かれたり、二通りに変わったりしない。 -/
theorem Behavior.changes_names_nodup {before after : List Behavior}
    (hb : Behavior.NamesDistinct before) (ha : Behavior.NamesDistinct after) :
    ((Behavior.changes before after).map Behavior.Change.name).Nodup := by
  unfold Behavior.changes
  simp only [List.map_append, List.map_map]
  rw [List.map_congr_left (g := Behavior.name) (fun b _ => by simp only [Function.comp]; split <;> rfl)]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact ha.sublist (List.filter_sublist.map _)
  · simp only [Function.comp_def, Behavior.Change.name]
    exact hb.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
  · intro x hx y hy hxy
    simp only [List.mem_map, List.mem_filter, Function.comp_def, Behavior.Change.name] at hx hy
    obtain ⟨b, ⟨hb, hbn⟩, rfl⟩ := hx
    obtain ⟨o, ⟨⟨_, _⟩, hno⟩, rfl⟩ := hy
    simp only [decide_eq_true_eq, not_exists, not_and] at hno hbn
    exact hno b (List.mem_filter.mpr ⟨hb, by simpa using hbn⟩) hxy

/-- 名前が重ならない並びで、振る舞い `b` を、同じ名前の別の振る舞い `b'` に替えると、変化は、`b` を `b'` に変える（`modify`）一つだけである。
前提だけが違う振る舞いに替えても、変える（`modify`）に数えられる。 -/
theorem Behavior.changes_replace {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : Behavior.NamesDistinct (l₁ ++ b :: l₂)) (hn : b'.name = b.name) (hne : b' ≠ b) :
    Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂) = [.modify b b'] := by
  have hx : ∀ x ∈ l₁ ++ l₂, x.name ≠ b.name := by
    unfold Behavior.NamesDistinct at hd
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hd
    intro x hx he
    rcases List.mem_append.mp hx with h | h
    · exact hd.2.2 _ (List.mem_map.mpr ⟨x, h, rfl⟩) _ List.mem_cons_self he
    · exact hd.2.1.1 (List.mem_map.mpr ⟨x, h, he⟩)
  have hb : b ∉ l₁ ∧ b ∉ l₂ := by
    constructor <;> intro h <;> exact hx b (by simp [h]) rfl
  have hb' : b' ∉ l₁ ∧ b' ∉ l₂ := by
    constructor <;> intro h <;> exact hx b' (by simp [h]) hn
  open Classical in
  have hg : (l₁ ++ b :: l₂).filter (fun x => decide (x ∉ l₁ ++ b' :: l₂)) = [b] := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha]),
      List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha])]
    simp [hb.1, hb.2, hne.symm]
  open Classical in
  have hf : (l₁ ++ b' :: l₂).filter (fun x => decide (x ∉ l₁ ++ b :: l₂)) = [b'] := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha]),
      List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha])]
    simp [hb'.1, hb'.2, hne]
  unfold Behavior.changes
  rw [hg, hf]
  simp [hn]

/-- 名前が重ならない並びで、振る舞いの前提を絞り、もとと違う振る舞いになれば、変化は、それを変える（`modify`）一つだけである。 -/
theorem Behavior.changes_restrict {l₁ l₂ : List Behavior} {b : Behavior} {P : Factor.Case b.factors → Prop}
    (hd : Behavior.NamesDistinct (l₁ ++ b :: l₂)) (hne : b.restrict P ≠ b) :
    Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b.restrict P :: l₂) = [.modify b (b.restrict P)] :=
  Behavior.changes_replace hd rfl hne

open Classical in
/-- 名前が重ならない並びで、外から見える振る舞いを同じ名前の別の振る舞いに替えると、その変化は外から見える。
前提だけを変えても、外の巻き込みに数えられる。 -/
theorem Behavior.changes_replace_exposed {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : Behavior.NamesDistinct (l₁ ++ b :: l₂)) (hn : b'.name = b.name) (hne : b' ≠ b) (he : b.Exposed) :
    (Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂)).filter (fun x => decide x.Exposed) = [.modify b b'] := by
  rw [Behavior.changes_replace hd hn hne]
  simp [Behavior.Change.Exposed, he]

/-! ## 期待される振る舞いのドキュメント

仕様のドキュメントの種類のうち、期待される振る舞いのドキュメント。文書の知識（Documentation）を、期待される振る舞いに当てはめる。
因子と水準の働きは、振る舞いを畳み込むユースケースのドキュメントも使う（`Need.genre`）。 -/

section
open Knowledge.Documentation

/-- 状態は何でできていて、それぞれどの値をとるのか（期待される振る舞いの因子と水準） -/
def Behavior.Reader.Question.factors : Topic := ⟨"状態は何でできていて、それぞれどの値をとるのか"⟩

/-- どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか（期待される振る舞いの、状態と引数の組と期待値） -/
def Behavior.Reader.Question.expected : Topic := ⟨"どの操作を、どの状態で、どの引数を渡して動かすと、どの状態になると期待されるのか"⟩

/-- 因子と水準。状態を形づくる因子と、それぞれがとる水準を、表で示す。 -/
def Behavior.Move.factors : Move where
  name := "因子と水準"
  answers t := t = Behavior.Reader.Question.factors
  style s := s.format.Tabular

/-- 期待値。振る舞い（操作）ごとに、引数の状態と、期待値（意図された新たな状態）を、表で示す。どの状態にも期待値がある。 -/
def Behavior.Move.expected : Move where
  name := "期待値"
  answers t := t = Behavior.Reader.Question.expected
  style s := s.format.Tabular ∧ s.diction.Concrete

/-- 期待される振る舞いのドキュメントの種類。因子と水準のあとに期待値を置く。
Issue と PR と同じく、節をまたいで同じ語を使い、言い直さない。 -/
def Behavior.genre : Genre :=
  ⟨[Behavior.Move.factors, Behavior.Move.expected], fun ss => Diction.NoRephrasing (ss.map (·.diction))⟩

/-- 検算。期待値だけの期待される振る舞いのドキュメントは、種類に従わない（因子と水準を省けない）。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["期待値"]) :
    ¬(⟨Behavior.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, Behavior.genre, h]; decide

end

end Knowledge.Development
