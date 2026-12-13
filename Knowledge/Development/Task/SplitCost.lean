import Knowledge.Development.Task.Model
import Knowledge.Development.Developer.Model
import Knowledge.Development.PullRequest.Model

/-! # 割り方のモデル

Issue の割り方（計画の子の分け方）は、子の PR で人が払う認知負荷を決める。割り方が下手だと、子の PR に逸脱が増え、
人が確かめる検証の費用が重なる。並行する子の作業領域が重なれば、あとの子の PR で衝突を解く費用もかかる。
そこで、割り方の費用を、子ごとの、人が確かめる費用と逸脱の費用に、作業領域が重なる並行な子の組ごとの衝突の費用を足したものとする。
割り方を比べるには、子の PR が出る前に測れなければならないので、どれも割る時点の断面から見込む。

二つの費用は、逆を向くことがある。一つの操作をレイヤーで割ると、子は作業領域に沿うので作業領域の外に触れにくいが、
子の要件は内部の言葉になり、既定の形から外れる（`Task.GoodForm`）。操作そのものは、それを仕様に加える子でしか確かめられない。
操作の単位で割ると、その逆になる。どちらか一方だけを数えると、割り方を見誤る。

ただし、間違えたときに戻すのが高いもの、戻せないもの（取り返しのつかなさ）は、人が払う費用より優先する。
割り方は、外の巻き込み、中の巻き込み、人が払う費用の順に、辞書式に比べる（`Task.Plan.SplitNoWorse`）。

割り方が正しいか（`Task.Plan.HealthyAt`）は条件の段で問う。うまいかは、同じ親の、別の健全な割り方と辞書式に比べる程度である。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 人が確かめる費用 -/

/-- 自動の証拠が含む。自動で確かめられる証拠 `automated`（CI のテストなど）が、振る舞い `b` の操作に、組 `x` の状態と引数を渡して動かし、
期待値と照合する。どの証拠が何を含むかは、人が判定する。 -/
opaque Evidence.Covers : List Evidence → (b : Behavior) → b.guard.Case → Prop

open Classical in
/-- 仕様に加える振る舞い。変更要件を断面 `a` の仕様に当てた振る舞いのうち、`a` にないもの。 -/
noncomputable def Task.addedBehaviors (t : Task) (a : Artifact) : List Behavior :=
  (t.changeRequest.applySpec a.spec).behaviors.filter fun b => decide (b ∉ a.spec.behaviors)

open Classical in
/-- 人が確かめる費用（見込み）。仕様に加える振る舞いの組み合わせのうち、外から見える振る舞いのものと、自動の証拠が含まないものを、
人が確かめる費用の和。自動の証拠が含む組み合わせは、何度確かめても人の負荷にならないので、外から見えなければ数えない。
外から見える振る舞いは、自動の証拠が含んでいても、人が実動作で確かめる（`Verification.trusted`）ので数える。
外から見える振る舞いの変化は本番に出ると戻せないので、人の費用より確かめを優先する。 -/
noncomputable def Task.checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) : Nat :=
  ((t.addedBehaviors a).map fun b =>
    ((b.cases.filter fun x => decide (b.Exposed ∨ ¬Evidence.Covers automated b x)).map (c.check b)).sum).sum

open Classical in
/-- 外から見える振る舞いを人が確かめる費用（見込み）。仕様に加える外から見える振る舞いの、どの組み合わせも人が確かめる費用の和。
自動の証拠によらない。 -/
noncomputable def Task.exposedCheckCost (c : Developer) (a : Artifact) (t : Task) : Nat :=
  (((t.addedBehaviors a).filter fun b => decide b.Exposed).map fun b => (b.cases.map (c.check b)).sum).sum

/-- リファクタリングは、仕様に振る舞いを加えない。仕様を変えないため。 -/
theorem Task.addedBehaviors_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.addedBehaviors a = [] := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  simp [Task.addedBehaviors, hj, Artifact.ChangeRequest.applySpec_keep, Artifact.spec]

/-- リファクタリングの子は、人が確かめる費用が 0 である。振る舞いを加えないので、加えた振る舞いを人が確かめることがない。 -/
theorem Task.checkCost_of_refactoring (c : Developer) (automated : List Evidence) {t : Task} (h : t.Refactoring)
    (a : Artifact) : t.checkCost c automated a = 0 := by
  simp [Task.checkCost, Task.addedBehaviors_of_refactoring h a]

/-! ## 逸脱の費用

割る時点の断面から見込める逸脱を数える。写しを入れるかは実装を書くまで分からないので、見込まない。 -/

/-- 作業領域の外に触れる見込み。作業領域の外を断面 `a` のままにして、変更後の仕様を、正しく、設計ルールに適合して実現する成果物がない。
作業領域の中だけでは作れないので、子の PR は作業領域の外に触れる理由を持つことになる。 -/
def Task.ForcedOutOfWorkArea (a : Artifact) (t : Task) : Prop :=
  ¬∃ b : Artifact, b.spec = t.changeRequest.applySpec a.spec ∧ b.Correct ∧ b.Conforms ∧ Artifact.SameOutside t.workArea a b

/-- 正しく、設計ルールに適合する断面では、リファクタリングは作業領域の外に触れずに済む。断面そのものが、変更後の仕様を実現するため。 -/
theorem Task.not_forcedOutOfZone_of_refactoring {a : Artifact} {t : Task} (h : t.Refactoring)
    (hc : a.Correct) (hf : a.Conforms) : ¬t.ForcedOutOfWorkArea a := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact fun hn => hn ⟨a, by rw [hj, Artifact.ChangeRequest.applySpec_keep], hc, hf, Map.Zone.SameOutside.refl _ a.map⟩

/-- 見積もりを超える見込み。変更の作業の作業領域に、断面 `a` でエントロピーがあり、先にリファクタリングを待たない。
乱れた作業領域では、既定路線の費用を見積もっても、乱れた分を読むことになる。 -/
def Task.Plan.OverrunExpected (c : Developer) (a : Artifact) (p : Task.Plan) : Prop :=
  ¬p.task.Refactoring ∧ 0 < a.entropy c p.task.workArea ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring

/-- 先にリファクタリングを待つ子は、見積もりを超える見込みがない。 -/
theorem Task.Plan.not_overrunExpected_of_waits (c : Developer) (a : Artifact) {p : Task.Plan}
    (h : ∃ w ∈ p.waitsFor, w.task.Refactoring) : ¬p.OverrunExpected c a :=
  fun hn => hn.2.2 h

/-- 既定の形から外れる見込み。変更の作業が、使う人から見た言葉で書かれ、一通りの実動作確認で確かめられる形（`Task.GoodForm`）でない。
レイヤーで割った子の要件は、内部の言葉になり、外から観測できないので、ここに入る。 -/
def Task.OffForm (upper : DomainModeling.Context) (t : Task) : Prop :=
  ¬t.Refactoring ∧ ¬t.GoodForm upper

open Classical in
/-- 見積もりの超過の費用（見込み）。見積もりを超える見込みの子は、作業領域のエントロピー分を余計に読む。
理由を書いて読む費用で数えると、超過の重さが作業領域の乱れ方によらなくなり、リファクタリングの効き目が現れないため、読む費用で数える。 -/
noncomputable def Task.Plan.overrunCost (c : Developer) (a : Artifact) (p : Task.Plan) : Nat :=
  if p.OverrunExpected c a then a.entropy c p.task.workArea else 0

open Classical in
/-- 逸脱の費用（見込み）。割る時点で見込める逸脱のうち、作業領域の外と既定の形には、それぞれ理由を書いて読む費用がかかる。
見積もりの超過には、作業領域のエントロピー分の読む費用（`Task.Plan.overrunCost`）がかかる。 -/
noncomputable def Task.Plan.deviationCost (c : Developer) (upper : DomainModeling.Context) (a : Artifact) (p : Task.Plan) : Nat :=
  c.justify * ((if p.task.ForcedOutOfWorkArea a then 1 else 0) + (if p.task.OffForm upper then 1 else 0)) +
    p.overrunCost c a

/-- 既定の形から外れる子は、少なくとも理由一つ分の逸脱の費用がかかる。 -/
theorem Task.Plan.justify_le_deviationCost_of_offForm (c : Developer) (a : Artifact) {upper : DomainModeling.Context}
    {p : Task.Plan} (h : p.task.OffForm upper) : c.justify ≤ p.deviationCost c upper a := by
  unfold Task.Plan.deviationCost
  rw [ite_eq_left h]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)

/-- エントロピーがある作業領域の変更の子は、先にリファクタリングを待たなければ、作業領域のエントロピー分を読む。
エントロピーが 0 なら、超過の見込みはなく、読む費用も 0 なので、どちらでも作業領域のエントロピーに等しい。 -/
theorem Task.Plan.overrunCost_of_not_waits (c : Developer) (a : Artifact) {p : Task.Plan} (hr : ¬p.task.Refactoring)
    (hw : ¬∃ w ∈ p.waitsFor, w.task.Refactoring) : p.overrunCost c a = a.entropy c p.task.workArea := by
  unfold Task.Plan.overrunCost
  by_cases he : 0 < a.entropy c p.task.workArea
  · rw [ite_eq_left ⟨hr, he, hw⟩]
  · rw [ite_eq_right fun h => he h.2.1]; omega

/-- 先にリファクタリングを待つ子は、見積もりの超過の費用が 0 である。 -/
theorem Task.Plan.overrunCost_of_waits (c : Developer) (a : Artifact) {p : Task.Plan}
    (h : ∃ w ∈ p.waitsFor, w.task.Refactoring) : p.overrunCost c a = 0 := by
  simp [Task.Plan.overrunCost, Task.Plan.not_overrunExpected_of_waits c a h]

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子は逸脱の費用が 0 である。 -/
theorem Task.Plan.deviationCost_of_refactoring (c : Developer) (upper : DomainModeling.Context) {a : Artifact}
    {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) : p.deviationCost c upper a = 0 := by
  have h1 := Task.not_forcedOutOfZone_of_refactoring h hc hf
  have h2 : ¬p.OverrunExpected c a := fun hn => hn.1 h
  have h3 : ¬p.task.OffForm upper := fun hn => hn.1 h
  simp [Task.Plan.deviationCost, Task.Plan.overrunCost, h1, h2, h3]

/-! ## 衝突の費用

並行して進めた子の作業領域が重なると、あとから入る子の PR で、先に入った子の変更との衝突を解く。衝突をどう解いたかは、
解いた人が PR の文書に書き、承認者が読む。これは逸脱の理由一つを書いて読む費用と同じ形なので、同じ単位（`Developer.justify`）で数える。
衝突は、作業領域と子どうしの順番だけで決まるので、割る時点の断面と計画から、子の PR が出る前に見込める。 -/

/-- 先に来る。子 `p` から子 `q` まで、子どうしの「先に済んでいなければならない」（`Task.Plan.Precedes`）をたどれる。
直接の前後だけを見ると、`p` → `m` → `q` と並ぶ `p` と `q` を並行と見誤るので、たどる。 -/
def Task.Plan.Ordered (i p q : Task.Plan) : Prop :=
  Relation.TransGen (fun a b => a ∈ i.children ∧ b ∈ i.children ∧ a.Precedes b) p q

/-- 並行して進められる。どちらの子も、もう一方の後に来ない。 -/
def Task.Plan.Parallel (i p q : Task.Plan) : Prop :=
  ¬i.Ordered p q ∧ ¬i.Ordered q p

/-- 衝突する。二つの子の作業領域が重なり（`Map.Zone.Overlaps`）、並行して進められる。
一方がもう一方の後に来る組は、あとの子が先の子の変更の上で作るので、衝突を解かない。作業領域が重ならない組は、同じファイルに触れない。 -/
def Task.Plan.Conflicts (i p q : Task.Plan) : Prop :=
  p.task.workArea.Overlaps q.task.workArea ∧ i.Parallel p q

/-- 衝突することは、対称である。 -/
theorem Task.Plan.Conflicts.symm {i p q : Task.Plan} (h : i.Conflicts p q) : i.Conflicts q p :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

open Classical in
/-- 並びの、位置の違う二つの要素の組のうち、`P` を満たすものの数。前の要素を `x`、後の要素を `y` として `P x y` を問う。 -/
noncomputable def pairCount {α : Type} (P : α → α → Prop) : List α → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (P x y)).length + pairCount P xs

theorem pairCount_map {α β : Type} (P : α → α → Prop) (f : β → α) (l : List β) :
    pairCount P (l.map f) = pairCount (fun a b => P (f a) (f b)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pairCount, ih, List.filter_map, Function.comp_def]

private theorem length_filter_le {α : Type} {P Q : α → Prop} {l : List α} (h : ∀ y ∈ l, Q y → P y) :
    open Classical in (l.filter fun y => decide (Q y)).length ≤ (l.filter fun y => decide (P y)).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hq : Q x
    · simp [hq, h x List.mem_cons_self hq, ih]
    · by_cases hp : P x <;> simp [hq, hp] <;> omega

private theorem length_filter_lt {α : Type} {P Q : α → Prop} {l : List α} (h : ∀ y ∈ l, Q y → P y) {b : α}
    (hb : b ∈ l) (hp : P b) (hq : ¬Q b) :
    open Classical in (l.filter fun y => decide (Q y)).length < (l.filter fun y => decide (P y)).length := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    have h' : ∀ y ∈ l, Q y → P y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hb with rfl | hb
    · have := length_filter_le h'
      simp [hp, hq]
      omega
    · have := ih h' hb
      by_cases hqx : Q x
      · simp [hqx, h x List.mem_cons_self hqx, this]
      · by_cases hpx : P x <;> simp [hqx, hpx] <;> omega

theorem pairCount_le {α : Type} {P Q : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, Q x y → P x y) : pairCount Q l ≤ pairCount P l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have h1 := length_filter_le (l := l) (P := P x) (Q := Q x)
      fun y hy => h x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
    have h2 := ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [pairCount]
    omega

theorem pairCount_lt {α : Type} {P Q : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, Q x y → P x y) {a b : α} (hs : List.Sublist [a, b] l) (hp : P a b) (hq : ¬Q a b) :
    pairCount Q l < pairCount P l := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    have h' : ∀ a ∈ l, ∀ b ∈ l, Q a b → P a b := fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    have hx : ∀ y ∈ l, Q x y → P x y := fun y hy => h x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
    simp only [pairCount]
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, hr, hs⟩
    · have := ih h' hs
      have := length_filter_le hx
      omega
    · obtain ⟨rfl, rfl⟩ := List.cons.inj hr
      have := length_filter_lt hx (hs.subset List.mem_cons_self) hp hq
      have := pairCount_le h'
      omega

theorem pairCount_congr {α : Type} {P Q : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, Q x y ↔ P x y) : pairCount Q l = pairCount P l :=
  Nat.le_antisymm (pairCount_le fun x hx y hy => (h x hx y hy).mp)
    (pairCount_le fun x hx y hy => (h x hx y hy).mpr)

theorem pairCount_cons_of_none {α : Type} {P : α → α → Prop} {x : α} {l : List α}
    (h : ∀ y ∈ l, ¬P x y) : pairCount P (x :: l) = pairCount P l := by
  simp only [pairCount]
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  simp

/-- 衝突する組の数。子の並びの、位置の違う二つの子の組のうち、衝突するもの。
同じ計画が並びに二度あれば、作業領域が空でなく順番に循環がないかぎり、自分自身と衝突する組として数える。 -/
noncomputable def Task.Plan.conflictCount (i : Task.Plan) : Nat :=
  pairCount i.Conflicts i.children

/-- 衝突の費用（見込み）。衝突する組ごとに、衝突をどう解いたかを書いて読む費用がかかる。 -/
noncomputable def Task.Plan.conflictCost (c : Developer) (i : Task.Plan) : Nat :=
  c.justify * i.conflictCount

/-- 順番を保つ写しは、先に来ることを保つ。子を `f` で写し、写した子がどれも新しい計画の子で、
子どうしの「先に済んでいなければならない」を保てば、たどった順番も保たれる。 -/
theorem Task.Plan.Ordered.map {i j : Task.Plan} {f : Task.Plan → Task.Plan}
    (hm : ∀ x ∈ i.children, f x ∈ j.children)
    (hp : ∀ x ∈ i.children, ∀ y ∈ i.children, x.Precedes y → (f x).Precedes (f y)) {x y : Task.Plan}
    (h : i.Ordered x y) : j.Ordered (f x) (f y) := by
  induction h with
  | single e => exact .single ⟨hm _ e.1, hm _ e.2.1, hp _ e.1 _ e.2.1 e.2.2⟩
  | tail _ e ih => exact .tail ih ⟨hm _ e.1, hm _ e.2.1, hp _ e.1 _ e.2.1 e.2.2⟩

/-! ## 割り方の費用 -/

open Classical in
/-- リファクタリングの子が作業領域を読む費用（見込み）。リファクタリングは、作業領域の乱れを読んで整えるので、作業領域のエントロピー分を読む。
変更の子は 0 とする。変更の子が乱れを読む費用は、見積もりの超過（`Task.Plan.overrunCost`）で数える。 -/
noncomputable def Task.Plan.refactoringCost (c : Developer) (a : Artifact) (p : Task.Plan) : Nat :=
  if p.task.Refactoring then a.entropy c p.task.workArea else 0

/-- 子の費用（見込み）。子が表す作業の、人が確かめる費用と逸脱の費用と、リファクタリングが作業領域を読む費用の和。 -/
noncomputable def Task.Plan.childCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (p : Task.Plan) : Nat :=
  p.task.checkCost c automated a + p.deviationCost c upper a + p.refactoringCost c a

/-- 割り方の費用（見込み）。計画の子ごとの費用と、並行する子の作業領域が重なって起きる衝突の費用の和。
割る時点の断面 `a` と計画から見込むので、子の PR が出る前に、割り方どうしを比べられる。 -/
noncomputable def Task.Plan.splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.childCost c automated upper a)).sum + i.conflictCost c

/-- 子の費用は、割り方の費用に含まれる。 -/
theorem Task.Plan.childCost_le_splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i p : Task.Plan} (hp : p ∈ i.children) :
    p.childCost c automated upper a ≤ i.splitCost c automated upper a :=
  Nat.le_trans (Knowledge.InformationArchitecture.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)) (Nat.le_add_right _ _)

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子の費用は、作業領域のエントロピーである。振る舞いを加えず、作業領域の外に触れず、
見積もりの超過も既定の形も問われず、作業領域の乱れを読む費用だけがかかるため。 -/
theorem Task.Plan.childCost_of_refactoring (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) :
    p.childCost c automated upper a = a.entropy c p.task.workArea := by
  simp [Task.Plan.childCost, Task.checkCost_of_refactoring c automated h a,
    Task.Plan.deviationCost_of_refactoring c upper h hc hf, Task.Plan.refactoringCost, h]

end Knowledge.Development
