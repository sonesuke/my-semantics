import Knowledge.Development.Task.Model
import Knowledge.Development.Developer.Model
import Knowledge.Development.PullRequest.Model

/-! # 割り方のモデル

Issue の割り方（計画の子の分け方）は、子の PR で人が払う認知負荷を決める。割り方が下手だと、子の PR に逸脱が増え、
人が確かめる検証の費用が重なる。並行する子の区域が重なれば、あとの子の PR で衝突を解く費用もかかる。
そこで、割り方の費用を、子ごとの、人が確かめる費用と逸脱の費用に、区域が重なる並行な子の組ごとの衝突の費用を足したものとする。
割り方を比べるには、子の PR が出る前に測れなければならないので、どれも割る時点の断面から見込む。

二つの費用は、逆を向くことがある。一つの操作をレイヤーで割ると、子は区域に沿うので区域の外に触れにくいが、
子の要件は内部の言葉になり、既定の形から外れる（`Task.GoodForm`）。操作そのものは、それを仕様に加える子でしか確かめられない。
操作の単位で割ると、その逆になる。どちらか一方だけを数えると、割り方を見誤る。

ただし、間違えたときに戻すのが高いもの、戻せないもの（取り返しのつかなさ）は、人が払う費用より優先する。
割り方は、外の巻き込み、中の巻き込み、人が払う費用の順に、辞書式に比べる（`Task.Plan.SplitNoWorse`）。

割り方が正しいか（`Task.Plan.HealthyAt`）は条件の段で問う。うまいかは、同じ親の、別の健全な割り方と辞書式に比べる程度である。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Map)
open Knowledge.Discipline (NoWorse)

/-! ## 人が確かめる費用 -/

/-- 自動の証拠が含む。自動で確かめられる証拠 `automated`（CI のテストなど）が、振る舞い `b` の操作を状態 `c` を引数にして動かし、
期待値と照合する。どの証拠が何を含むかは、人が判定する。 -/
opaque Evidence.Covers : List Evidence → (b : Behavior) → Factor.Case b.factors → Prop

open Classical in
/-- 仕様に加える振る舞い。変更要件を断面 `a` の仕様に当てた振る舞いのうち、`a` にないもの。 -/
noncomputable def Task.addedBehaviors (t : Task) (a : Artifact) : List Behavior :=
  (t.changeRequest.applySpec a.spec).behaviors.filter fun b => decide (b ∉ a.behaviors)

open Classical in
/-- 人が確かめる費用（見込み）。仕様に加える振る舞いの組み合わせのうち、外から見える振る舞いのものと、自動の証拠が含まないものを、
人が確かめる費用の和。自動の証拠が含む組み合わせは、何度確かめても人の負荷にならないので、外から見えなければ数えない。
外から見える振る舞いは、自動の証拠が含んでいても、人が実動作で確かめる（`Verification.trusted`）ので数える。
外から見える振る舞いの変化は本番に出ると戻せないので、人の費用より確かめを優先する。 -/
noncomputable def Task.checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) : Nat :=
  ((t.addedBehaviors a).map fun b =>
    (((Factor.cases b.factors).filter fun x => decide (b.Exposed ∨ ¬Evidence.Covers automated b x)).map (c.check b)).sum).sum

open Classical in
/-- 外から見える振る舞いを人が確かめる費用（見込み）。仕様に加える外から見える振る舞いの、どの組み合わせも人が確かめる費用の和。
自動の証拠によらない。 -/
noncomputable def Task.exposedCheckCost (c : Developer) (a : Artifact) (t : Task) : Nat :=
  (((t.addedBehaviors a).filter fun b => decide b.Exposed).map fun b => ((Factor.cases b.factors).map (c.check b)).sum).sum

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

/-- 区域の外に触れる見込み。区域の外を断面 `a` のままにして、変更後の仕様を、正しく、設計ルールに適合して実現する成果物がない。
区域の中だけでは作れないので、子の PR は区域の外に触れる理由を持つことになる。 -/
def Task.ForcedOutOfZone (a : Artifact) (t : Task) : Prop :=
  ¬∃ b : Artifact, b.spec = t.changeRequest.applySpec a.spec ∧ b.Correct ∧ b.Conforms ∧ Artifact.SameOutside t.zone a b

/-- 正しく、設計ルールに適合する断面では、リファクタリングは区域の外に触れずに済む。断面そのものが、変更後の仕様を実現するため。 -/
theorem Task.not_forcedOutOfZone_of_refactoring {a : Artifact} {t : Task} (h : t.Refactoring)
    (hc : a.Correct) (hf : a.Conforms) : ¬t.ForcedOutOfZone a := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  exact fun hn => hn ⟨a, by rw [hj, Artifact.ChangeRequest.applySpec_keep], hc, hf, Map.Zone.SameOutside.refl _ a.map⟩

/-- 見積もりを超える見込み。変更の作業の区域に、断面 `a` でエントロピーがあり、先にリファクタリングを待たない。
乱れた区域では、既定路線の費用を見積もっても、乱れた分を読むことになる。 -/
def Task.Plan.OverrunExpected (c : Developer) (a : Artifact) (p : Task.Plan) : Prop :=
  ¬p.task.Refactoring ∧ 0 < a.entropy c p.task.zone ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring

/-- 先にリファクタリングを待つ子は、見積もりを超える見込みがない。 -/
theorem Task.Plan.not_overrunExpected_of_waits (c : Developer) (a : Artifact) {p : Task.Plan}
    (h : ∃ w ∈ p.waitsFor, w.task.Refactoring) : ¬p.OverrunExpected c a :=
  fun hn => hn.2.2 h

/-- 既定の形から外れる見込み。変更の作業が、要求の言葉で書かれ、一通りの実動作確認で確かめられる形（`Task.GoodForm`）でない。
レイヤーで割った子の要件は、内部の言葉になり、外から観測できないので、ここに入る。 -/
def Task.OffForm (upper : DomainModeling.Context) (t : Task) : Prop :=
  ¬t.Refactoring ∧ ¬t.GoodForm upper

open Classical in
/-- 見積もりの超過の費用（見込み）。見積もりを超える見込みの子は、区域のエントロピー分を余計に読む。
理由を書いて読む費用で数えると、超過の重さが区域の乱れ方によらなくなり、リファクタリングの効き目が現れないため、読む費用で数える。 -/
noncomputable def Task.Plan.overrunCost (c : Developer) (a : Artifact) (p : Task.Plan) : Nat :=
  if p.OverrunExpected c a then a.entropy c p.task.zone else 0

open Classical in
/-- 逸脱の費用（見込み）。割る時点で見込める逸脱のうち、区域の外と既定の形には、それぞれ理由を書いて読む費用がかかる。
見積もりの超過には、区域のエントロピー分の読む費用（`Task.Plan.overrunCost`）がかかる。 -/
noncomputable def Task.Plan.deviationCost (c : Developer) (upper : DomainModeling.Context) (a : Artifact) (p : Task.Plan) : Nat :=
  c.justify * ((if p.task.ForcedOutOfZone a then 1 else 0) + (if p.task.OffForm upper then 1 else 0)) +
    p.overrunCost c a

/-- 既定の形から外れる子は、少なくとも理由一つ分の逸脱の費用がかかる。 -/
theorem Task.Plan.justify_le_deviationCost_of_offForm (c : Developer) (a : Artifact) {upper : DomainModeling.Context}
    {p : Task.Plan} (h : p.task.OffForm upper) : c.justify ≤ p.deviationCost c upper a := by
  unfold Task.Plan.deviationCost
  rw [ite_eq_left h]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _)

/-- エントロピーがある区域の変更の子は、先にリファクタリングを待たなければ、区域のエントロピー分を読む。
エントロピーが 0 なら、超過の見込みはなく、読む費用も 0 なので、どちらでも区域のエントロピーに等しい。 -/
theorem Task.Plan.overrunCost_of_not_waits (c : Developer) (a : Artifact) {p : Task.Plan} (hr : ¬p.task.Refactoring)
    (hw : ¬∃ w ∈ p.waitsFor, w.task.Refactoring) : p.overrunCost c a = a.entropy c p.task.zone := by
  unfold Task.Plan.overrunCost
  by_cases he : 0 < a.entropy c p.task.zone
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

並行して進めた子の区域が重なると、あとから入る子の PR で、先に入った子の変更との衝突を解く。衝突をどう解いたかは、
解いた人が PR の文書に書き、承認者が読む。これは逸脱の理由一つを書いて読む費用と同じ形なので、同じ単位（`Developer.justify`）で数える。
衝突は、区域と子どうしの順番だけで決まるので、割る時点の断面と計画から、子の PR が出る前に見込める。 -/

/-- 先に来る。子 `p` から子 `q` まで、子どうしの「先に済んでいなければならない」（`Task.Plan.Precedes`）をたどれる。
直接の前後だけを見ると、`p` → `m` → `q` と並ぶ `p` と `q` を並行と見誤るので、たどる。 -/
def Task.Plan.Ordered (i p q : Task.Plan) : Prop :=
  Relation.TransGen (fun a b => a ∈ i.children ∧ b ∈ i.children ∧ a.Precedes b) p q

/-- 並行して進められる。どちらの子も、もう一方の後に来ない。 -/
def Task.Plan.Parallel (i p q : Task.Plan) : Prop :=
  ¬i.Ordered p q ∧ ¬i.Ordered q p

/-- 衝突する。二つの子の区域が重なり（`Map.Zone.Overlaps`）、並行して進められる。
一方がもう一方の後に来る組は、あとの子が先の子の変更の上で作るので、衝突を解かない。区域が重ならない組は、同じファイルに触れない。 -/
def Task.Plan.Conflicts (i p q : Task.Plan) : Prop :=
  p.task.zone.Overlaps q.task.zone ∧ i.Parallel p q

/-- 衝突することは、対称である。 -/
theorem Task.Plan.Conflicts.symm {i p q : Task.Plan} (h : i.Conflicts p q) : i.Conflicts q p :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

open Classical in
/-- 並びの、位置の違う二つの要素の組のうち、`P` を満たすものの数。前の要素を `x`、後の要素を `y` として `P x y` を問う。 -/
private noncomputable def pairCount {α : Type} (P : α → α → Prop) : List α → Nat
  | [] => 0
  | x :: xs => (xs.filter fun y => decide (P x y)).length + pairCount P xs

private theorem pairCount_map {α β : Type} (P : α → α → Prop) (f : β → α) (l : List β) :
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

private theorem pairCount_le {α : Type} {P Q : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, Q x y → P x y) : pairCount Q l ≤ pairCount P l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have h1 := length_filter_le (l := l) (P := P x) (Q := Q x)
      fun y hy => h x List.mem_cons_self y (List.mem_cons_of_mem _ hy)
    have h2 := ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [pairCount]
    omega

private theorem pairCount_lt {α : Type} {P Q : α → α → Prop} {l : List α}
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

private theorem pairCount_congr {α : Type} {P Q : α → α → Prop} {l : List α}
    (h : ∀ x ∈ l, ∀ y ∈ l, Q x y ↔ P x y) : pairCount Q l = pairCount P l :=
  Nat.le_antisymm (pairCount_le fun x hx y hy => (h x hx y hy).mp)
    (pairCount_le fun x hx y hy => (h x hx y hy).mpr)

private theorem pairCount_cons_of_none {α : Type} {P : α → α → Prop} {x : α} {l : List α}
    (h : ∀ y ∈ l, ¬P x y) : pairCount P (x :: l) = pairCount P l := by
  simp only [pairCount]
  rw [List.filter_eq_nil_iff.mpr (by simpa using h)]
  simp

/-- 衝突する組の数。子の並びの、位置の違う二つの子の組のうち、衝突するもの。
同じ計画が並びに二度あれば、区域が空でなく順番に循環がないかぎり、自分自身と衝突する組として数える。 -/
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
/-- リファクタリングの子が区域を読む費用（見込み）。リファクタリングは、区域の乱れを読んで整えるので、区域のエントロピー分を読む。
変更の子は 0 とする。変更の子が乱れを読む費用は、見積もりの超過（`Task.Plan.overrunCost`）で数える。 -/
noncomputable def Task.Plan.refactoringCost (c : Developer) (a : Artifact) (p : Task.Plan) : Nat :=
  if p.task.Refactoring then a.entropy c p.task.zone else 0

/-- 子の費用（見込み）。子が表す作業の、人が確かめる費用と逸脱の費用と、リファクタリングが区域を読む費用の和。 -/
noncomputable def Task.Plan.childCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (p : Task.Plan) : Nat :=
  p.task.checkCost c automated a + p.deviationCost c upper a + p.refactoringCost c a

/-- 割り方の費用（見込み）。計画の子ごとの費用と、並行する子の区域が重なって起きる衝突の費用の和。
割る時点の断面 `a` と計画から見込むので、子の PR が出る前に、割り方どうしを比べられる。 -/
noncomputable def Task.Plan.splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.childCost c automated upper a)).sum + i.conflictCost c

/-- 子の費用は、割り方の費用に含まれる。 -/
theorem Task.Plan.childCost_le_splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i p : Task.Plan} (hp : p ∈ i.children) :
    p.childCost c automated upper a ≤ i.splitCost c automated upper a :=
  Nat.le_trans (Knowledge.InformationArchitecture.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)) (Nat.le_add_right _ _)

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子の費用は、区域のエントロピーである。振る舞いを加えず、区域の外に触れず、
見積もりの超過も既定の形も問われず、区域の乱れを読む費用だけがかかるため。 -/
theorem Task.Plan.childCost_of_refactoring (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) :
    p.childCost c automated upper a = a.entropy c p.task.zone := by
  simp [Task.Plan.childCost, Task.checkCost_of_refactoring c automated h a,
    Task.Plan.deviationCost_of_refactoring c upper h hc hf, Task.Plan.refactoringCost, h]

/-! ## 取り返しのつかなさ

間違えたときに戻すのが高いもの、戻せないものは、人が払う費用より優先する。人が払う費用をどれだけ下げても、
取り返しのつかなさが増える埋め合わせにはならない。取り返しのつかなさには、二つある。
- 外の巻き込み：外から見える振る舞いの変化。本番に出ると、利用者の操作やデータが残るので、戻せない。
- 中の巻き込み：その子の上に積まれる子。待つ子が多いほど、間違えたときにやり直す子が増える（戻すのが高い）。
重みをつけて足すと、人が払う費用で取り返しのつかなさを埋め合わせられてしまうので、足さずに、外の巻き込み、中の巻き込み、
人が払う費用の順に比べる（辞書式）。どれも割り方の費用と同じく、割る時点の断面から見込む。 -/

open Classical in
/-- 外から見える振る舞いの変化（見込み）。変更要件を断面 `a` の仕様に当てたときの振る舞いの変化（`Behavior.changes`）のうち、
外から見えるもの（`Behavior.Change.Exposed`）。 -/
noncomputable def Task.exposedChanges (t : Task) (a : Artifact) : List Behavior.Change :=
  (Behavior.changes a.behaviors (t.changeRequest.applySpec a.spec).behaviors).filter fun x => decide x.Exposed

/-- 外の巻き込み（見込み）。作業が加える・除く・変える、外から見える振る舞いの数。 -/
noncomputable def Task.outerReach (t : Task) (a : Artifact) : Nat :=
  (t.exposedChanges a).length

/-- リファクタリングは、外から見える振る舞いを変えない。仕様を変えないため。 -/
theorem Task.exposedChanges_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.exposedChanges a = [] := by
  obtain ⟨j, hj⟩ := t.changeRequest_of_refactoring h
  simp [Task.exposedChanges, hj, Artifact.ChangeRequest.applySpec_keep, Artifact.spec, Behavior.changes_self]

/-- リファクタリングは、外を巻き込まない。 -/
theorem Task.outerReach_of_refactoring {t : Task} (h : t.Refactoring) (a : Artifact) : t.outerReach a = 0 := by
  simp [Task.outerReach, Task.exposedChanges_of_refactoring h a]

open Classical in
/-- 仕様に加える振る舞いが外から見えれば、外を巻き込む。加える振る舞いは、外から見える振る舞いの変化（加える・変える）の後の側になるため。 -/
theorem Task.outerReach_pos_of_exposed {t : Task} {a : Artifact} {b : Behavior} (hb : b ∈ t.addedBehaviors a)
    (he : b.Exposed) : 0 < t.outerReach a := by
  unfold Task.outerReach Task.exposedChanges Behavior.changes
  refine List.length_pos_of_mem (a := match (a.behaviors.filter fun o => decide (o ∉ (t.changeRequest.applySpec a.spec).behaviors)).find?
      (fun o => decide (o.name = b.name)) with
    | some o => .modify o b
    | none => .add b) (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩), ?_⟩)
  split <;> simp [Behavior.Change.Exposed, he]

/-- 外を巻き込まず、自動の証拠が、仕様に加える振る舞いのどの組み合わせも含めば、人が確かめる費用は 0 である。
外を巻き込まなければ、仕様に加える振る舞いはどれも外から見えないため（`Task.outerReach_pos_of_exposed`）。 -/
theorem Task.checkCost_eq_zero_of_covers (c : Developer) {automated : List Evidence} {a : Artifact} {t : Task}
    (ho : t.outerReach a = 0) (h : ∀ b ∈ t.addedBehaviors a, ∀ x, Evidence.Covers automated b x) :
    t.checkCost c automated a = 0 := by
  unfold Task.checkCost
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  have hne : ¬b.Exposed := fun he => by have := Task.outerReach_pos_of_exposed hb he; omega
  rw [List.filter_eq_nil_iff.mpr (by simpa [hne] using fun x _ => h b hb x)]
  rfl

open Classical in
/-- 自動の証拠をどれだけ足しても、人が確かめる費用は、外から見える振る舞いを人が確かめる費用より小さくならない。 -/
theorem Task.exposedCheckCost_le_checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) :
    t.exposedCheckCost c a ≤ t.checkCost c automated a := by
  unfold Task.exposedCheckCost Task.checkCost
  induction t.addedBehaviors a with
  | nil => simp
  | cons b l ih =>
    by_cases he : b.Exposed
    · have hf : (Factor.cases b.factors).filter (fun x => decide (b.Exposed ∨ ¬Evidence.Covers automated b x)) =
          Factor.cases b.factors := List.filter_eq_self.mpr fun x _ => by simp [he]
      simp only [List.map_cons, List.sum_cons, hf]
      simp only [List.filter_cons, he, decide_true, ite_true, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, he, decide_false, List.map_cons, List.sum_cons]
      simp only [Bool.false_eq_true, ite_false]
      omega

/-- 割り方の外の巻き込み（見込み）。子ごとの外の巻き込みの和。子はどれも、マージされれば外に出うるので、
途中の子が外に出した振る舞いを後の子が変え直す割り方は、そのぶん大きくなる。 -/
noncomputable def Task.Plan.outerReach (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.task.outerReach a)).sum

open Classical in
/-- 子 `p` を待つ子。`p` の後に来る（`Task.Plan.Ordered`）子。直接待つ子だけでなく、それを待つ子も `p` の上に積まれる。 -/
noncomputable def Task.Plan.waiters (i p : Task.Plan) : List Task.Plan :=
  i.children.filter fun q => decide (i.Ordered p q)

/-- 子 `p` の中の巻き込み（見込み）。`p` を推移的に待つ子の数。 -/
noncomputable def Task.Plan.waiterCount (i p : Task.Plan) : Nat :=
  (i.waiters p).length

/-- 割り方の中の巻き込み（見込み）。子ごとの中の巻き込みの和。 -/
noncomputable def Task.Plan.innerReach (i : Task.Plan) : Nat :=
  (i.children.map i.waiterCount).sum

/-- 割り方 `j` は `i` より悪くない（辞書式）。外の巻き込みが大きくなく、同じなら中の巻き込みが大きくなく、それも同じなら
人が払う費用（`Task.Plan.splitCost`）が大きくない。段ごとに程度の規則（`NoWorse`）で比べ、前の段が同じときだけ次の段に進む。
重みをつけて足さないので、前の段の差は、後の段のどんな差でも埋め合わせられない。 -/
def Task.Plan.SplitNoWorse (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (j i : Task.Plan) : Prop :=
  NoWorse (Task.Plan.outerReach a) j i ∧
    (i.outerReach a = j.outerReach a → NoWorse Task.Plan.innerReach j i ∧
      (i.innerReach = j.innerReach → NoWorse (Task.Plan.splitCost c automated upper a) j i))

/-- どの割り方も、自分より悪くない。 -/
theorem Task.Plan.SplitNoWorse.refl (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : i.SplitNoWorse c automated upper a i :=
  ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩

/-- 悪くないことは、重ねられる。 -/
theorem Task.Plan.SplitNoWorse.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {i j k : Task.Plan} (hkj : k.SplitNoWorse c automated upper a j)
    (hji : j.SplitNoWorse c automated upper a i) : k.SplitNoWorse c automated upper a i := by
  obtain ⟨hkj1, hkj2⟩ := hkj
  obtain ⟨hji1, hji2⟩ := hji
  simp only [NoWorse] at *
  refine ⟨Nat.le_trans hkj1 hji1, fun hik => ?_⟩
  have hij : i.outerReach a = j.outerReach a := by omega
  have hjk : j.outerReach a = k.outerReach a := by omega
  obtain ⟨hkj3, hkj4⟩ := hkj2 hjk
  obtain ⟨hji3, hji4⟩ := hji2 hij
  refine ⟨Nat.le_trans hkj3 hji3, fun hikn => ?_⟩
  exact Nat.le_trans (hkj4 (by omega)) (hji4 (by omega))

/-- 外の巻き込みが大きい割り方は、人が払う費用がどれだけ小さくても、悪くないとは言えない。 -/
theorem Task.Plan.not_splitNoWorse_of_outerReach_lt {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {i j : Task.Plan} (h : i.outerReach a < j.outerReach a) :
    ¬j.SplitNoWorse c automated upper a i :=
  fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hn.1)

/-- 外の巻き込みが同じで、中の巻き込みが大きい割り方は、人が払う費用がどれだけ小さくても、悪くないとは言えない。 -/
theorem Task.Plan.not_splitNoWorse_of_innerReach_lt {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {i j : Task.Plan} (ho : j.outerReach a = i.outerReach a)
    (h : i.innerReach < j.innerReach) : ¬j.SplitNoWorse c automated upper a i :=
  fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (hn.2 ho.symm).1)

/-- 外の巻き込みも中の巻き込みも同じなら、悪くないことは、人が払う費用が大きくないことである。 -/
theorem Task.Plan.splitNoWorse_iff_of_eq {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {i j : Task.Plan} (ho : j.outerReach a = i.outerReach a) (hn : j.innerReach = i.innerReach) :
    j.SplitNoWorse c automated upper a i ↔ j.splitCost c automated upper a ≤ i.splitCost c automated upper a :=
  ⟨fun h => (h.2 ho.symm).2 hn.symm, fun h => ⟨Nat.le_of_eq ho, fun _ => ⟨Nat.le_of_eq hn, fun _ => h⟩⟩⟩

/-! ## 割り方のうまさ

割り方が正しいか（`Task.Plan.HealthyAt`）は二択でしか言えない。うまさには、割る費用と、逸脱・人が確かめる費用のあいだにトレードオフがあり、
線を引くと恣意的になるので、程度として持つ。同じ親の、別の健全な割り方と比べる。比べ方は辞書式なので、うまさも段ごとに持つ。
外の巻き込みの超過は、相手の中の最小との差。中の巻き込みの超過は、外の巻き込みが最小の相手の中の最小との差。
割り方のエントロピー（人が払う費用の超過）は、外と中の巻き込みが最小の相手の中の最小との差。
ソースの適合（条件）と、読む費用・エントロピー（`Artifact.entropy`、程度）の関係と同じ形である。 -/

/-- 比べる相手の割り方。同じ親の作業（根の `task`、つまり親の要件）を、断面 `a` で健全に割る計画。
待つリファクタリングと子の分け方は、割り方の一部なので、違ってよい。 -/
def Task.Plan.SplitRival (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  j.task = i.task ∧ j.HealthyAt a merged

open Classical in
/-- 計画のうち `P` を満たすものの `f` の最小。満たすものがなければ `d`。 -/
private noncomputable def leastOf (P : Task.Plan → Prop) (f : Task.Plan → Nat) (d : Nat) : Nat :=
  if h : ∃ n, ∃ j, P j ∧ f j = n then Classical.choose (exists_least h) else d

private theorem leastOf_le {P : Task.Plan → Prop} {f : Task.Plan → Nat} {d : Nat} {j : Task.Plan} (hj : P j) :
    leastOf P f d ≤ f j := by
  have h : ∃ n, ∃ j, P j ∧ f j = n := ⟨_, j, hj, rfl⟩
  simp only [leastOf, h, dite_true]
  exact (Classical.choose_spec (exists_least h)).2 _ ⟨j, hj, rfl⟩

private theorem leastOf_attained {P : Task.Plan → Prop} {f : Task.Plan → Nat} {d : Nat} (h : ∃ j, P j) :
    ∃ j, P j ∧ f j = leastOf P f d := by
  obtain ⟨j, hj⟩ := h
  have h' : ∃ n, ∃ j, P j ∧ f j = n := ⟨_, j, hj, rfl⟩
  simp only [leastOf, h', dite_true]
  exact (Classical.choose_spec (exists_least h')).1

private theorem leastOf_congr {P Q : Task.Plan → Prop} {f : Task.Plan → Nat} {d d' : Nat}
    (hpq : ∀ k, P k ↔ Q k) (h : ∃ j, P j) : leastOf P f d = leastOf Q f d' := by
  obtain ⟨x, hx, hxe⟩ := leastOf_attained (f := f) (d := d) h
  obtain ⟨y, hy, hye⟩ := leastOf_attained (f := f) (d := d') (let ⟨j, hj⟩ := h; ⟨j, (hpq j).mp hj⟩)
  have := leastOf_le (f := f) (d := d) ((hpq y).mpr hy)
  have := leastOf_le (f := f) (d := d') ((hpq x).mp hx)
  omega

/-- 最小の外の巻き込み。比べる相手の外の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastOuterReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.SplitRival a merged) (·.outerReach a) (i.outerReach a)

/-- 外の巻き込みが最小の相手。 -/
def Task.Plan.OuterLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.SplitRival a merged j ∧ j.outerReach a = i.leastOuterReach a merged

/-- 最小の中の巻き込み。外の巻き込みが最小の相手の中の巻き込みのうち、最小のもの。相手がなければ、今の値とする。 -/
noncomputable def Task.Plan.leastInnerReach (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.OuterLeast a merged) Task.Plan.innerReach i.innerReach

/-- 外と中の巻き込みが最小の相手。 -/
def Task.Plan.InnerLeast (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.OuterLeast a merged j ∧ j.innerReach = i.leastInnerReach a merged

/-- 最小の割り方の費用。外と中の巻き込みが最小の相手の、割り方の費用のうち、最小のもの。相手がなければ、今の費用とする。
取り返しのつかなさが最小でない相手の費用は、どれだけ小さくても比べない。 -/
noncomputable def Task.Plan.leastSplitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  leastOf (i.InnerLeast a merged) (·.splitCost c automated upper a) (i.splitCost c automated upper a)

/-- 外の巻き込みの超過。外の巻き込みが、同じ親で達成できる最小を超える分。 -/
noncomputable def Task.Plan.outerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.outerReach a - i.leastOuterReach a merged

/-- 中の巻き込みの超過。中の巻き込みが、外の巻き込みが最小の相手で達成できる最小を超える分。 -/
noncomputable def Task.Plan.innerExcess (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.innerReach - i.leastInnerReach a merged

/-- 割り方のエントロピー。割り方の費用が、外と中の巻き込みが最小の相手で達成できる最小の費用を超える分。 -/
noncomputable def Task.Plan.splitEntropy (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.splitCost c automated upper a - i.leastSplitCost c automated upper a merged

/-- 最小の外の巻き込みは、比べる相手のどれの外の巻き込みより大きくない。 -/
theorem Task.Plan.leastOuterReach_le {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) : i.leastOuterReach a merged ≤ j.outerReach a :=
  leastOf_le hj

/-- 最小の中の巻き込みは、外の巻き込みが最小の相手のどれの中の巻き込みより大きくない。 -/
theorem Task.Plan.leastInnerReach_le {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.OuterLeast a merged j) : i.leastInnerReach a merged ≤ j.innerReach :=
  leastOf_le hj

/-- 最小の割り方の費用は、外と中の巻き込みが最小の相手のどれの費用より大きくない。 -/
theorem Task.Plan.leastSplitCost_le (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.InnerLeast a merged j) :
    i.leastSplitCost c automated upper a merged ≤ j.splitCost c automated upper a :=
  leastOf_le hj

/-- 比べる相手があれば、外の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_outerLeast {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j) : ∃ j, i.OuterLeast a merged j :=
  leastOf_attained h

/-- 比べる相手があれば、外と中の巻き込みが最小の相手がある。 -/
theorem Task.Plan.exists_innerLeast {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan}
    (h : ∃ j, i.SplitRival a merged j) : ∃ j, i.InnerLeast a merged j :=
  leastOf_attained (Task.Plan.exists_outerLeast h)

/-- 比べる相手があれば、最小の割り方の費用は、外と中の巻き込みが最小の相手のどれかの費用である。 -/
theorem Task.Plan.leastSplitCost_attained (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : ∃ j, i.SplitRival a merged j) :
    ∃ j, i.InnerLeast a merged j ∧ j.splitCost c automated upper a = i.leastSplitCost c automated upper a merged :=
  leastOf_attained (Task.Plan.exists_innerLeast h)

/-- 健全な割り方は、自分自身と比べられる。 -/
theorem Task.Plan.splitRival_self {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    i.SplitRival a merged i :=
  ⟨rfl, h⟩

/-- 健全な割り方では、外の巻き込みの超過、中の巻き込みの超過、割り方のエントロピーがどれも 0 であることと、
同じ親のどの健全な割り方と比べても悪くない（`Task.Plan.SplitNoWorse`）ことは一致する。 -/
theorem Task.Plan.splitEntropy_eq_zero_iff (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    (i.outerExcess a merged = 0 ∧ i.innerExcess a merged = 0 ∧ i.splitEntropy c automated upper a merged = 0) ↔
      ∀ j, i.SplitRival a merged j → i.SplitNoWorse c automated upper a j := by
  have hs : ∃ j, i.SplitRival a merged j := ⟨i, Task.Plan.splitRival_self h⟩
  have hio := Task.Plan.leastOuterReach_le (Task.Plan.splitRival_self h)
  unfold Task.Plan.outerExcess Task.Plan.innerExcess Task.Plan.splitEntropy
  constructor
  · rintro ⟨h1, h2, h3⟩ j hj
    have hjo := Task.Plan.leastOuterReach_le hj
    refine ⟨by show i.outerReach a ≤ j.outerReach a; omega, fun he => ?_⟩
    have hjl : i.OuterLeast a merged j := ⟨hj, by omega⟩
    have hjn := Task.Plan.leastInnerReach_le hjl
    refine ⟨by show i.innerReach ≤ j.innerReach; omega, fun hn => ?_⟩
    have hjc := Task.Plan.leastSplitCost_le c automated upper (⟨hjl, by omega⟩ : i.InnerLeast a merged j)
    show i.splitCost c automated upper a ≤ j.splitCost c automated upper a
    omega
  · intro hm
    obtain ⟨j0, hj0, hj0e⟩ := Task.Plan.exists_outerLeast hs
    have h0 : i.outerReach a ≤ j0.outerReach a := (hm j0 hj0).1
    have hio' : i.OuterLeast a merged i := ⟨Task.Plan.splitRival_self h, by omega⟩
    obtain ⟨j1, ⟨hj1, hj1o⟩, hj1n⟩ := Task.Plan.exists_innerLeast hs
    have h1 : i.innerReach ≤ j1.innerReach := ((hm j1 hj1).2 (by omega)).1
    have hin := Task.Plan.leastInnerReach_le hio'
    have hil : i.InnerLeast a merged i := ⟨hio', by omega⟩
    obtain ⟨j2, ⟨⟨hj2, hj2o⟩, hj2n⟩, hj2e⟩ := Task.Plan.leastSplitCost_attained c automated upper hs
    have h2 : i.splitCost c automated upper a ≤ j2.splitCost c automated upper a :=
      ((hm j2 hj2).2 (by omega)).2 (by omega)
    have := Task.Plan.leastSplitCost_le c automated upper hil
    exact ⟨by omega, by omega, by omega⟩

/-- 同じ親に、外の巻き込みがより小さい健全な割り方があれば、外の巻き込みの超過は正である。 -/
theorem Task.Plan.outerExcess_pos_of_lower {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) (hlt : j.outerReach a < i.outerReach a) : 0 < i.outerExcess a merged := by
  have := Task.Plan.leastOuterReach_le hj
  unfold Task.Plan.outerExcess
  omega

/-- 同じ親の、外の巻き込みが最小の健全な割り方に、中の巻き込みがより小さいものがあれば、中の巻き込みの超過は正である。 -/
theorem Task.Plan.innerExcess_pos_of_lower {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.OuterLeast a merged j) (hlt : j.innerReach < i.innerReach) : 0 < i.innerExcess a merged := by
  have := Task.Plan.leastInnerReach_le hj
  unfold Task.Plan.innerExcess
  omega

/-- 同じ親の、外と中の巻き込みが最小の健全な割り方に、より費用の小さいものがあれば、割り方のエントロピーは正である。
取り返しのつかなさが最小でない割り方は、どれだけ安くても、エントロピーを正にしない。 -/
theorem Task.Plan.splitEntropy_pos_of_cheaper (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.InnerLeast a merged j)
    (hlt : j.splitCost c automated upper a < i.splitCost c automated upper a) :
    0 < i.splitEntropy c automated upper a merged := by
  have := Task.Plan.leastSplitCost_le c automated upper hj
  unfold Task.Plan.splitEntropy
  omega

/-! ## リファクタリングを先に置く費用

エントロピーがある区域に k 個の変更の子が触れるとき、先頭にリファクタリングを足して k 個がそれを待つと、
k 個の子はそれぞれ区域の乱れを読まずに済み、代わりにリファクタリングの子が一度だけ読む。
割り方の費用は、区域のエントロピーの (k - 1) 倍だけ下がる。`Issue.RefactoringFirst` の費用の裏づけである。
衝突の費用は変えない前提を置く。区域 `z` に触れる子は `ks` のすべてで、ほかの子 `os` の区域は `z` と重ならない。
足す `r` は今の子でなく、どの子も `r` より先に来ない。`r` が `os` と並行で区域が重なれば、衝突が本当に増えるため。 -/

/-- リファクタリング `r` を待たせた計画。 -/
def Task.Plan.waitOn (r p : Task.Plan) : Task.Plan :=
  { p with waitsFor := r :: p.waitsFor }

/-- 先にリファクタリングを置いた割り方。子 `ks` が `r` を待ち、`r` を先頭の子に足す。ほかの子 `os` はそのまま。 -/
def Task.Plan.refactorFirst (i r : Task.Plan) (ks os : List Task.Plan) : Task.Plan :=
  { i with children := r :: (ks.map r.waitOn ++ os) }

/-- リファクタリングを待たせても、子の費用は、見積もりの超過の費用のほかは変わらない。 -/
theorem Task.Plan.childCost_waitOn (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {r p : Task.Plan} (hr : r.task.Refactoring) (hp : ¬p.task.Refactoring)
    (hw : ¬∃ w ∈ p.waitsFor, w.task.Refactoring) :
    (r.waitOn p).childCost c automated upper a + a.entropy c p.task.zone = p.childCost c automated upper a := by
  have h1 : (r.waitOn p).overrunCost c a = 0 :=
    Task.Plan.overrunCost_of_waits c a ⟨r, List.mem_cons_self .., hr⟩
  have h2 := Task.Plan.overrunCost_of_not_waits c a hp hw
  have hd : (r.waitOn p).deviationCost c upper a + a.entropy c p.task.zone = p.deviationCost c upper a := by
    unfold Task.Plan.deviationCost
    rw [h1, h2]
    rfl
  have h3 : (r.waitOn p).task.checkCost c automated a = p.task.checkCost c automated a := rfl
  have h4 : (r.waitOn p).refactoringCost c a = p.refactoringCost c a := rfl
  unfold Task.Plan.childCost
  omega

/-- 子を組 `L` で対応させた二つの計画で、対応する子どうしの「先に済んでいなければならない」が一致し、
新しい計画の子のうち対応のないものには前の子がなければ、対応する子どうしの「先に来る」も一致する。 -/
private theorem ordered_iff_of_pairs {i j : Task.Plan} {L : List (Task.Plan × Task.Plan)}
    (h1 : ∀ z ∈ L, z.1 ∈ i.children ∧ z.2 ∈ j.children) (hi : ∀ x ∈ i.children, ∃ z ∈ L, z.1 = x)
    (hj : ∀ x ∈ j.children, (∃ z ∈ L, z.2 = x) ∨ ∀ y ∈ j.children, ¬y.Precedes x)
    (he : ∀ z ∈ L, ∀ w ∈ L, (z.2.Precedes w.2 ↔ z.1.Precedes w.1)) {z w : Task.Plan × Task.Plan}
    (hz : z ∈ L) (hw : w ∈ L) : j.Ordered z.2 w.2 ↔ i.Ordered z.1 w.1 := by
  constructor
  · suffices ∀ b, j.Ordered z.2 b → ∀ w ∈ L, w.2 = b → i.Ordered z.1 w.1 from fun h => this _ h w hw rfl
    intro b h
    induction h with
    | single e =>
      intro w hw hwb; subst hwb
      exact .single ⟨(h1 z hz).1, (h1 w hw).1, (he z hz w hw).mp e.2.2⟩
    | @tail m _ hab e ih =>
      intro w hw hwb; subst hwb
      rcases hj m e.1 with ⟨zm, hzm, rfl⟩ | hn
      · exact .tail (ih zm hzm rfl) ⟨(h1 zm hzm).1, (h1 w hw).1, (he zm hzm w hw).mp e.2.2⟩
      · cases hab with
        | single e' => exact absurd e'.2.2 (hn _ e'.1)
        | tail _ e' => exact absurd e'.2.2 (hn _ e'.1)
  · suffices ∀ b, i.Ordered z.1 b → ∀ w ∈ L, w.1 = b → j.Ordered z.2 w.2 from fun h => this _ h w hw rfl
    intro b h
    induction h with
    | single e =>
      intro w hw hwb; subst hwb
      exact .single ⟨(h1 z hz).2, (h1 w hw).2, (he z hz w hw).mpr e.2.2⟩
    | @tail m _ _ e ih =>
      intro w hw hwb; subst hwb
      obtain ⟨zm, hzm, rfl⟩ := hi _ e.1
      exact .tail (ih zm hzm rfl) ⟨(h1 zm hzm).2, (h1 w hw).2, (he zm hzm w hw).mpr e.2.2⟩

/-- 計画は、自分の待つリファクタリングの一つではない。 -/
private theorem not_mem_waitsFor_self (r : Task.Plan) : r ∉ r.waitsFor := fun h => by
  have := List.sizeOf_lt_of_mem h
  cases r
  simp at this
  omega

/-- 先にリファクタリングを置いた割り方の子と、元の子の対応。`r` を待たせた子と、そのままの子を組 `L` で元の子に対応させると、
対応する子どうしの「先に来る」は一致し、どの子も `r` より先に来ない。`r` が今の子でなく、どの子も `r` より先に来ず、
待たせる子 `ks` が変更の子であれば成り立つ。 -/
private theorem refactorFirst_pairs {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    ∃ L : List (Task.Plan × Task.Plan), L = ks.map (fun p => (p, r.waitOn p)) ++ os.map (fun o => (o, o)) ∧
      (i.refactorFirst r ks os).children = r :: L.map Prod.snd ∧ i.children = L.map Prod.fst ∧
      (∀ z ∈ L, z.2.task = z.1.task) ∧ (∀ y ∈ (i.refactorFirst r ks os).children, ¬y.Precedes r) ∧
      ∀ z ∈ L, ∀ w ∈ L, ((i.refactorFirst r ks os).Ordered z.2 w.2 ↔ i.Ordered z.1 w.1) := by
  let L := ks.map (fun p => (p, r.waitOn p)) ++ os.map (fun o => (o, o))
  have hj : (i.refactorFirst r ks os).children = r :: L.map Prod.snd := by
    simp [L, Task.Plan.refactorFirst, List.map_append, List.map_map, Function.comp_def]
  have hiL : i.children = L.map Prod.fst := by
    simp [L, hi, List.map_append, List.map_map, Function.comp_def]
  have hL : ∀ z ∈ L, z.2.task = z.1.task ∧ (z.2.waitsFor = z.1.waitsFor ∨ z.2.waitsFor = r :: z.1.waitsFor) ∧
      (z.1.task.Refactoring → z.2 = z.1) := by
    intro z hz
    simp only [L, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨p, hp, rfl⟩ | ⟨o, _, rfl⟩
    · exact ⟨rfl, .inr rfl, fun h => absurd h (hk p hp)⟩
    · exact ⟨rfl, .inl rfl, fun _ => rfl⟩
  have hL1 : ∀ z ∈ L, z.1 ∈ i.children := fun z hz => by
    rw [hiL]; exact List.mem_map_of_mem hz
  have hL2 : ∀ z ∈ L, z.2 ∈ (i.refactorFirst r ks os).children := fun z hz => by
    rw [hj]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hz)
  -- 対応する子どうしの「先に済んでいなければならない」は一致する
  have hpre : ∀ z ∈ L, ∀ w : Task.Plan, ∀ w' : Task.Plan, w'.task = w.task →
      (w'.waitsFor = w.waitsFor ∨ w'.waitsFor = r :: w.waitsFor) → (z.2.Precedes w' ↔ z.1.Precedes w) := by
    intro z hz w w' ht hw
    obtain ⟨hzt, _, hzr⟩ := hL z hz
    have hne : z.1 ≠ r := fun h => hrn.1 (h ▸ hL1 z hz)
    simp only [Task.Plan.Precedes, hzt, ht]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · rw [hzr h1] at h2
        rcases hw with hw | hw
        · rw [hw] at h2; exact .inr ⟨h1, h2⟩
        · rw [hw] at h2
          exact .inr ⟨h1, (List.mem_cons.mp h2).resolve_left hne⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · rw [hzr h1]
        rcases hw with hw | hw
        · exact .inr ⟨h1, hw ▸ h2⟩
        · exact .inr ⟨h1, hw ▸ List.mem_cons_of_mem _ h2⟩
  have hnr : ∀ y ∈ (i.refactorFirst r ks os).children, ¬y.Precedes r := by
    intro y hy
    rw [hj] at hy
    rcases List.mem_cons.mp hy with hyr | hy
    · rw [hyr]
      rintro (⟨q, hq, hqr⟩ | ⟨_, hrr⟩)
      · obtain ⟨jr, hjr⟩ := r.task.changeRequest_of_refactoring hr
        simp [Task.requirements, hjr, Artifact.ChangeRequest.keep] at hqr
      · exact not_mem_waitsFor_self r hrr
    · obtain ⟨zz, hzz, rfl⟩ := List.mem_map.mp hy
      exact fun h => hrn.2 _ (hL1 zz hzz) ((hpre zz hzz r r rfl (.inl rfl)).mp h)
  have hord : ∀ z ∈ L, ∀ w ∈ L, ((i.refactorFirst r ks os).Ordered z.2 w.2 ↔ i.Ordered z.1 w.1) := fun z hz w hw =>
    ordered_iff_of_pairs (fun z hz => ⟨hL1 z hz, hL2 z hz⟩)
      (fun x hx => by rw [hiL] at hx; exact List.mem_map.mp hx)
      (fun x hx => by
        rw [hj] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr hnr
        · exact .inl (List.mem_map.mp hx))
      (fun z hz w hw => hpre z hz w.1 w.2 (hL w hw).1 (hL w hw).2.1) hz hw
  exact ⟨L, rfl, hj, hiL, fun z hz => (hL z hz).1, hnr, hord⟩

/-- 先にリファクタリングを置いても、衝突する組の数は変わらない。区域 `z` のリファクタリング `r` が今の子でなく、
どの子も `r` より先に来ず、ほかの子 `os` の区域が `z` と重ならなければ成り立つ。`r` を待つ子 `ks` は `r` の後に来るので、
`r` と衝突しない。`os` は区域が `z` と重ならないので、`r` と衝突しない。`r` の前の子がないので、`r` を通る新しい順番は、
今の子どうしの並行を変えない。 -/
theorem Task.Plan.conflictCount_refactorFirst {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring) (hos : ∀ o ∈ os, ¬z.Overlaps o.task.zone)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r ks os).conflictCount = i.conflictCount := by
  let j := i.refactorFirst r ks os
  obtain ⟨L, hL, hj, hiL, hLt, _, hord⟩ := refactorFirst_pairs hi hr hk hrn
  have hnone : ∀ y ∈ L.map Prod.snd, ¬j.Conflicts r y := by
    intro y hy ⟨hov, hpar⟩
    simp only [hL, List.map_append, List.map_map, Function.comp_def, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩ | ⟨o, ho, rfl⟩
    · refine hpar.1 (.single ⟨by rw [hj]; exact List.mem_cons_self, ?_, .inr ⟨hr, List.mem_cons_self⟩⟩)
      rw [hj]
      exact List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨(p, r.waitOn p), by rw [hL]; exact List.mem_append_left _ (List.mem_map_of_mem hp), rfl⟩)
    · exact hos o ho (hrz ▸ hov)
  show pairCount j.Conflicts j.children = pairCount i.Conflicts i.children
  rw [hj, pairCount_cons_of_none hnone, hiL, pairCount_map, pairCount_map]
  refine pairCount_congr fun z hz w hw => ?_
  simp only [Task.Plan.Conflicts, Task.Plan.Parallel, hLt z hz, hLt w hw]
  exact and_congr Iff.rfl (and_congr (not_congr (hord z hz w hw)) (not_congr (hord w hw z hz)))

/-- 先にリファクタリングを置いた割り方の費用。区域 `z` にエントロピー `e` がある断面で、区域 `z` に触れる、どのリファクタリングも
待たない変更の子 `ks`（k 個）に、区域 `z` のリファクタリング `r` を待たせて先頭に足すと、割り方の費用は、
k 個の子がそれぞれ読んでいた `e` が消え、`r` が読む `e` が一つ加わる。 -/
theorem Task.Plan.splitCost_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.zone) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r ks os).splitCost c automated upper a + ks.length * a.entropy c z =
      i.splitCost c automated upper a + a.entropy c z := by
  have hcc := Task.Plan.conflictCount_refactorFirst hi hr hrz (fun p hp => (hk p hp).1) hos hrn
  rw [Task.Plan.splitCost, Task.Plan.splitCost, Task.Plan.conflictCost, Task.Plan.conflictCost, hcc]
  have hrc := Task.Plan.childCost_of_refactoring c automated upper hr hc hf
  rw [hrz] at hrc
  have hks : ∀ ks : List Task.Plan,
      (∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring) →
      ((ks.map r.waitOn).map (·.childCost c automated upper a)).sum + ks.length * a.entropy c z =
        (ks.map (·.childCost c automated upper a)).sum := by
    intro ks hk
    induction ks with
    | nil => simp
    | cons p ks ih =>
      have ⟨hp1, hp2, hp3⟩ := hk p List.mem_cons_self
      have hp := Task.Plan.childCost_waitOn c automated upper a hr hp1 hp3
      rw [hp2] at hp
      have := ih fun q hq => hk q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have := hks ks hk
  simp only [Task.Plan.refactorFirst, hi, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, hrc]
  omega

/-- 区域にエントロピーがあり、そこに触れる変更の子が二つ以上あれば、先にリファクタリングを置くと、割り方の費用は真に下がる。 -/
theorem Task.Plan.splitCost_refactorFirst_lt (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.zone) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r)
    (h2 : 2 ≤ ks.length) (he : 0 < a.entropy c z) :
    (i.refactorFirst r ks os).splitCost c automated upper a < i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz hk hos hrn
  have : 2 * a.entropy c z ≤ ks.length * a.entropy c z := Nat.mul_le_mul_right _ h2
  omega

/-- 区域に触れる変更の子が一つだけなら、先にリファクタリングを置いても、割り方の費用は変わらない。
その子が読む乱れを、リファクタリングの子が代わりに読むだけになるため。先にリファクタリングを置かない理由の、費用の裏づけになる。 -/
theorem Task.Plan.splitCost_refactorFirst_single (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r p : Task.Plan}
    {os : List Task.Plan} {z : Map.Zone} (hi : i.children = [p] ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hp : ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hos : ∀ o ∈ os, ¬z.Overlaps o.task.zone) (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    (i.refactorFirst r [p] os).splitCost c automated upper a = i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz (by simpa using hp) hos hrn
  simp only [List.length_singleton, Nat.one_mul] at h
  omega

/-! ## 割り直し

リファクタリングは、振る舞いを変えずに、読む費用を下げる。割り直しは、その Issue の木の版である。
親の要件（根の `task`）を変えずに、子の分け方と、子が待つリファクタリングを書き換え、健全さを保ったまま、割り方を辞書式に悪くしない
（`Task.Plan.SplitNoWorse`）。そのため、割り直しは取り返しのつかなさを増やさず、人が払う費用を下げるのは、取り返しのつかなさが同じときだけである。
先にリファクタリングを置くこと（`Task.Plan.refactorFirst`）は、人が払う費用を下げても、中の巻き込みを増やすので、割り直しではない
（`Task.Plan.not_resplit_refactorFirst`）。 -/

/-- 割り直し。割り方 `i` を `j` に書き換えることが、親の作業を変えず（同じ親の健全な割り方、`Task.Plan.SplitRival`）、
済んだ子を残し、割り方を辞書式に悪くしない。すでに取り込まれた子は取り消せないので、書き換えられるのは済んでいない子だけである。 -/
def Task.Plan.Resplit (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (a : Artifact)
    (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.SplitRival a merged j ∧ (∀ p ∈ i.children, p.DoneAt a merged → p ∈ j.children) ∧
    j.SplitNoWorse c automated upper a i

/-- 割り直しは、済んだ子を残す。 -/
theorem Task.Plan.Resplit.done_mem {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (h : i.Resplit c automated upper a merged j)
    {p : Task.Plan} (hp : p ∈ i.children) (hd : p.DoneAt a merged) : p ∈ j.children :=
  h.2.1 p hp hd

/-- 割り直したあとも、割り方は健全である。 -/
theorem Task.Plan.Resplit.healthyAt {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (h : i.Resplit c automated upper a merged j) :
    j.HealthyAt a merged :=
  h.1.2

/-- 割り直しは、親の要件を保つ。 -/
theorem Task.Plan.Resplit.requirements_eq {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) : j.requirements = i.requirements := by
  simp [Task.Plan.requirements, h.1.1]

/-- 割り直しは、外の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.outerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) : j.outerReach a ≤ i.outerReach a :=
  h.2.2.1

/-- 外の巻き込みが同じなら、割り直しは、中の巻き込みを増やさない。 -/
theorem Task.Plan.Resplit.innerReach_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) (ho : j.outerReach a = i.outerReach a) :
    j.innerReach ≤ i.innerReach :=
  (h.2.2.2 ho.symm).1

/-- 外と中の巻き込みが同じなら、割り直しは、人が払う費用を大きくしない。 -/
theorem Task.Plan.Resplit.splitCost_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) (ho : j.outerReach a = i.outerReach a)
    (hn : j.innerReach = i.innerReach) : j.splitCost c automated upper a ≤ i.splitCost c automated upper a :=
  ((h.2.2.2 ho.symm).2 hn.symm)

/-- 同じ親の健全な割り方どうしは、最小の外の巻き込み・最小の中の巻き込み・最小の割り方の費用が等しい。比べる相手は、親の作業だけで決まるため。 -/
theorem Task.Plan.leastSplitCost_eq_of_rival (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) :
    j.leastOuterReach a merged = i.leastOuterReach a merged ∧ j.leastInnerReach a merged = i.leastInnerReach a merged ∧
      j.leastSplitCost c automated upper a merged = i.leastSplitCost c automated upper a merged := by
  have hr : ∀ k, j.SplitRival a merged k ↔ i.SplitRival a merged k := fun k => by
    simp [Task.Plan.SplitRival, hj.1]
  have hs : ∃ k, j.SplitRival a merged k := ⟨j, Task.Plan.splitRival_self hj.2⟩
  have ho : j.leastOuterReach a merged = i.leastOuterReach a merged := leastOf_congr hr hs
  have hro : ∀ k, j.OuterLeast a merged k ↔ i.OuterLeast a merged k := fun k => by
    simp [Task.Plan.OuterLeast, hr k, ho]
  have hn : j.leastInnerReach a merged = i.leastInnerReach a merged :=
    leastOf_congr hro (Task.Plan.exists_outerLeast hs)
  have hrn : ∀ k, j.InnerLeast a merged k ↔ i.InnerLeast a merged k := fun k => by
    simp [Task.Plan.InnerLeast, hro k, hn]
  exact ⟨ho, hn, leastOf_congr hrn (Task.Plan.exists_innerLeast hs)⟩

/-- 割り直しで、外の巻き込みの超過は増えない。外の巻き込みが同じなら中の巻き込みの超過は増えず、外と中の巻き込みが同じなら
割り方のエントロピーは増えない。最小の値は割り直しで変わらず、割り方が辞書式に悪くならないため。 -/
theorem Task.Plan.Resplit.splitEntropy_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) :
    j.outerExcess a merged ≤ i.outerExcess a merged ∧
      (j.outerReach a = i.outerReach a → j.innerExcess a merged ≤ i.innerExcess a merged ∧
        (j.innerReach = i.innerReach →
          j.splitEntropy c automated upper a merged ≤ i.splitEntropy c automated upper a merged)) := by
  obtain ⟨ho, hn, hc⟩ := Task.Plan.leastSplitCost_eq_of_rival c automated upper h.1
  have h1 := h.outerReach_le
  unfold Task.Plan.outerExcess Task.Plan.innerExcess Task.Plan.splitEntropy
  refine ⟨by omega, fun he => ⟨by have := h.innerReach_le he; omega, fun hen => ?_⟩⟩
  have := h.splitCost_le he hen
  omega

/-- 先にリファクタリングを置いた割り方は、健全である。元の割り方が健全で、`r` がリファクタリングで今は Blocked でなく、
待たせる子 `ks` が変更の子であれば成り立つ。`r` が済んでいなければ `r` が進められる子になり、済んでいれば、
`r` を待つ子は元の子と同じく Blocked かどうかが決まるので、元の進められる子がそのまま進められる。 -/
theorem Task.Plan.refactorFirst_healthyAt {a : Artifact} {merged : Task.Plan → Prop} {i r : Task.Plan}
    {ks os : List Task.Plan} (hi : i.children = ks ++ os) (h : i.HealthyAt a merged) (hr : r.task.Refactoring)
    (hrb : ¬r.BlockedAt a merged) (hk : ∀ p ∈ ks, ¬p.task.Refactoring) :
    (i.refactorFirst r ks os).HealthyAt a merged := by
  have hdone : ∀ p ∈ ks, (r.waitOn p).DoneAt a merged ↔ p.DoneAt a merged := fun p hp => by
    simp [Task.Plan.DoneAt, Task.DoneAt, Task.Plan.waitOn, hk p hp]
  have hmem : ∀ q, q ∈ (i.refactorFirst r ks os).children ↔
      q = r ∨ (∃ p ∈ ks, r.waitOn p = q) ∨ q ∈ os := fun q => by
    simp [Task.Plan.refactorFirst]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := h.1 x (by simpa [Task.Plan.atoms, Task.Plan.refactorFirst] using hx)
    rw [hi, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ⟨r.waitOn p, (hmem _).mpr (.inr (.inl ⟨p, hp, rfl⟩)), hxp⟩
    · exact ⟨p, (hmem _).mpr (.inr (.inr hp)), hxp⟩
  · rintro ⟨q, hq, hqd⟩
    by_cases hm : merged r
    · have hu : ∃ c ∈ i.children, ¬c.DoneAt a merged := by
        rcases (hmem q).mp hq with rfl | ⟨p, hp, rfl⟩ | hq
        · exact absurd ((Task.doneAt_iff_of_refactoring hr).mpr hm) hqd
        · exact ⟨p, by rw [hi]; exact List.mem_append_left _ hp, fun hd => hqd ((hdone p hp).mpr hd)⟩
        · exact ⟨q, by rw [hi]; exact List.mem_append_right _ hq, hqd⟩
      obtain ⟨p, hp, hpd, hpb⟩ := h.2 hu
      rw [hi, List.mem_append] at hp
      rcases hp with hp | hp
      · refine ⟨r.waitOn p, (hmem _).mpr (.inr (.inl ⟨p, hp, rfl⟩)), fun hd => hpd ((hdone p hp).mp hd), ?_⟩
        rintro (hb | ⟨w, hw, hwr, hwm⟩)
        · exact hpb (.inl hb)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hwm hm
          · exact hpb (.inr ⟨w, hw, hwr, hwm⟩)
      · exact ⟨p, (hmem _).mpr (.inr (.inr hp)), hpd, hpb⟩
    · exact ⟨r, (hmem _).mpr (.inl rfl), fun hd => hm ((Task.doneAt_iff_of_refactoring hr).mp hd), hrb⟩

/-- 先にリファクタリングを置いても、外の巻き込みは変わらない。リファクタリングは外を巻き込まず、待たせても子の作業は変わらないため。 -/
theorem Task.Plan.outerReach_refactorFirst (a : Artifact) {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) :
    (i.refactorFirst r ks os).outerReach a = i.outerReach a := by
  have hks : ((ks.map r.waitOn).map (·.task.outerReach a)).sum = (ks.map (·.task.outerReach a)).sum := by
    simp [List.map_map, Function.comp_def, Task.Plan.waitOn]
  simp only [Task.Plan.outerReach, Task.Plan.refactorFirst, hi, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, Task.outerReach_of_refactoring hr a, hks, Nat.zero_add]

/-- 先にリファクタリングを置くと、中の巻き込みは、待たせた子の数だけ少なくとも増える。待たせた子がどれも、新しいリファクタリング `r` の
上に積まれ、元の子どうしの順番は変わらないため。`r` が今の子でなく、どの子も `r` より先に来ず、待たせる子 `ks` が変更の子であれば成り立つ。 -/
theorem Task.Plan.innerReach_refactorFirst {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) :
    i.innerReach + ks.length ≤ (i.refactorFirst r ks os).innerReach := by
  classical
  let j := i.refactorFirst r ks os
  obtain ⟨L, hL, hj, hiL, _, hnr, hord⟩ := refactorFirst_pairs hi hr hk hrn
  -- どの子も `r` より先に来ない
  have hno : ∀ x, ¬j.Ordered x r := fun x h => by
    cases h with
    | single e => exact hnr _ e.1 e.2.2
    | tail _ e => exact hnr _ e.1 e.2.2
  -- 元の子に対応する子を待つ子の数は、元の子を待つ子の数と同じ
  have hw : ∀ z ∈ L, j.waiterCount z.2 = i.waiterCount z.1 := fun z hz => by
    simp only [Task.Plan.waiterCount, Task.Plan.waiters]
    rw [hj, hiL, List.filter_cons, ite_eq_right (by simpa using hno z.2), List.filter_map, List.filter_map,
      List.length_map, List.length_map]
    congr 1
    exact List.filter_congr fun w hw => by simp only [Function.comp_def, decide_eq_decide]; exact hord z hz w hw
  have hsum : ((L.map Prod.snd).map j.waiterCount).sum = i.innerReach := by
    rw [Task.Plan.innerReach, hiL, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun z hz => hw z hz
  -- 待たせた子は、どれも `r` を待つ
  have hr' : ks.length ≤ j.waiterCount r := by
    have hsub : (ks.map r.waitOn).filter (fun q => decide (j.Ordered r q)) = ks.map r.waitOn := by
      refine List.filter_eq_self.mpr fun q hq => ?_
      have hqj : q ∈ j.children := by
        simp only [j, Task.Plan.refactorFirst]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hq)
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
      exact decide_eq_true (.single ⟨by simp [j, Task.Plan.refactorFirst], hqj, .inr ⟨hr, List.mem_cons_self⟩⟩)
    have : ((ks.map r.waitOn).filter fun q => decide (j.Ordered r q)).length ≤
        (j.children.filter fun q => decide (j.Ordered r q)).length :=
      (((List.sublist_append_left (ks.map r.waitOn) os).cons r).filter _).length_le
    rw [hsub, List.length_map] at this
    exact this
  show i.innerReach + ks.length ≤ (j.children.map j.waiterCount).sum
  rw [hj, List.map_cons, List.sum_cons, hsum]
  omega

/-- 先にリファクタリングを置くことは、割り直しではない。待たせる変更の子が一つでもあれば、外の巻き込みは変わらず、中の巻き込みが増えるので、
人が払う費用が下がっても（`Task.Plan.splitCost_refactorFirst_lt`）、辞書式には悪くなる。先にリファクタリングを置く決まり
（`Issue.RefactoringFirst`）は逸脱の段の規則なので、中の巻き込みが増えることは、置かない理由になりうる。 -/
theorem Task.Plan.not_resplit_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i r : Task.Plan} {ks os : List Task.Plan}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hk : ∀ p ∈ ks, ¬p.task.Refactoring)
    (hrn : r ∉ i.children ∧ ∀ x ∈ i.children, ¬x.Precedes r) (h1 : ks ≠ []) :
    ¬i.Resplit c automated upper a merged (i.refactorFirst r ks os) := fun h => by
  have hn := h.innerReach_le (Task.Plan.outerReach_refactorFirst a hi hr)
  have := Task.Plan.innerReach_refactorFirst hi hr hk hrn
  have := List.length_pos_iff.mpr h1
  omega

/-! ## 区域が重なる子を待たせる

区域が重なる並行な二つの子の一方を、もう一方の後に来るように割り直すと、その組は衝突しなくなる。子どうしの順番を保つかぎり、
ほかの組は並行でなくなることはあっても、新しく並行にはならないので、衝突は増えない。子の費用を大きくしなければ、
割り方の費用は真に下がる。待たせ方は、待たせる子の前提に、先の子が提案する要件を足す（`Task.Precedes`）か、先の子が
リファクタリングなら、待つリファクタリングに足す（`Task.Plan.waitOn`）。区域が重なる開いた Issue を待たせる決まりの、費用の裏づけである。 -/

private theorem sum_map_le {f g : Task.Plan → Nat} {l : List Task.Plan} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    omega

/-- 衝突していた組を順番に並べると、割り方の費用は真に下がる。子を `f` で写して割り直し、写しが子の費用を大きくせず、
区域を変えず、子どうしの「先に済んでいなければならない」を保ち、衝突していた二つの子 `p`・`q` について `p` の写しが
`q` の写しより先に来るなら成り立つ。衝突の組は増えず、`p`・`q` の組が一つ減るため。 -/
theorem Task.Plan.splitCost_lt_of_ordered (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i j : Task.Plan} {f : Task.Plan → Task.Plan} (hj : j.children = i.children.map f)
    (hcost : ∀ x ∈ i.children, (f x).childCost c automated upper a ≤ x.childCost c automated upper a)
    (hz : ∀ x ∈ i.children, (f x).task.zone = x.task.zone)
    (hp : ∀ x ∈ i.children, ∀ y ∈ i.children, x.Precedes y → (f x).Precedes (f y)) {p q : Task.Plan}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hpq : (f p).Precedes (f q))
    (hjus : 0 < c.justify) : j.splitCost c automated upper a < i.splitCost c automated upper a := by
  have hm : ∀ x ∈ i.children, f x ∈ j.children := fun x hx => hj ▸ List.mem_map_of_mem hx
  have hpm : p ∈ i.children ∧ q ∈ i.children := by
    rcases hs with hs | hs
    · exact ⟨hs.subset (by simp), hs.subset (by simp)⟩
    · exact ⟨hs.subset (by simp), hs.subset (by simp)⟩
  have hle : ∀ x ∈ i.children, ∀ y ∈ i.children, j.Conflicts (f x) (f y) → i.Conflicts x y :=
    fun x hx y hy h => ⟨by rw [← hz x hx, ← hz y hy]; exact h.1,
      fun ho => h.2.1 (Task.Plan.Ordered.map hm hp ho), fun ho => h.2.2 (Task.Plan.Ordered.map hm hp ho)⟩
  have hn : ¬j.Conflicts (f p) (f q) := fun h => h.2.1 (.single ⟨hm p hpm.1, hm q hpm.2, hpq⟩)
  have hlt : j.conflictCount < i.conflictCount := by
    unfold Task.Plan.conflictCount
    rw [hj, pairCount_map]
    rcases hs with hs | hs
    · exact pairCount_lt hle hs hc hn
    · exact pairCount_lt hle hs hc.symm fun h => hn h.symm
  have hsum : (j.children.map (·.childCost c automated upper a)).sum ≤
      (i.children.map (·.childCost c automated upper a)).sum := by
    rw [hj, List.map_map]
    exact sum_map_le hcost
  have := Nat.mul_lt_mul_of_pos_left hlt hjus
  unfold Task.Plan.splitCost Task.Plan.conflictCost
  omega

/-- 前提とする要件 `r` を足した計画。`r` を提案する子の後に来る。 -/
def Task.Plan.after (q : Task.Plan) (r : Requirement) : Task.Plan :=
  { q with task := { q.task with prerequisites := r :: q.task.prerequisites } }

/-- 前提とする要件を足しても、子の費用は変わらない。子の費用は、変更要件と区域と待つリファクタリングで決まり、前提によらないため。 -/
theorem Task.Plan.childCost_after (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (q : Task.Plan) (r : Requirement) :
    (q.after r).childCost c automated upper a = q.childCost c automated upper a :=
  rfl

/-- リファクタリングを待たせても、子の費用は大きくならない。見積もりを超える見込みがなくなることはあっても、ほかは変わらないため。 -/
theorem Task.Plan.childCost_waitOn_le (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {r : Task.Plan} (hr : r.task.Refactoring) (q : Task.Plan) :
    (r.waitOn q).childCost c automated upper a ≤ q.childCost c automated upper a := by
  have h1 : (r.waitOn q).overrunCost c a = 0 := Task.Plan.overrunCost_of_waits c a ⟨r, List.mem_cons_self, hr⟩
  have hd : (r.waitOn q).deviationCost c upper a ≤ q.deviationCost c upper a := by
    unfold Task.Plan.deviationCost
    rw [h1]
    exact Nat.le_add_right _ _
  exact Nat.add_le_add_right (Nat.add_le_add_left hd _) _

open Classical in
/-- 子 `q` を `q'` に置き換えた割り方。ほかの子はそのまま。 -/
noncomputable def Task.Plan.replace (i q q' : Task.Plan) : Task.Plan :=
  { i with children := i.children.map fun x => if x = q then q' else x }

/-- 子を置き換えても、済んだ子は残る。置き換えた子 `q` が済んでいなければ成り立つ。 -/
theorem Task.Plan.replace_done_mem {a : Artifact} {merged : Task.Plan → Prop} {i q q' : Task.Plan}
    (hd : ¬q.DoneAt a merged) : ∀ x ∈ i.children, x.DoneAt a merged → x ∈ (i.replace q q').children := by
  classical
  intro x hx hxd
  have hne : x ≠ q := fun h => hd (h ▸ hxd)
  exact List.mem_map.mpr ⟨x, hx, ite_eq_right hne⟩

/-- 子を置き換えることは、置き換えた子が済んでいず、置き換えた割り方が健全で、辞書式に悪くならなければ、割り直しである。 -/
theorem Task.Plan.resplit_replace {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i q q' : Task.Plan} (hh : (i.replace q q').HealthyAt a merged)
    (hd : ¬q.DoneAt a merged) (hle : (i.replace q q').SplitNoWorse c automated upper a i) :
    i.Resplit c automated upper a merged (i.replace q q') :=
  ⟨⟨rfl, hh⟩, Task.Plan.replace_done_mem hd, hle⟩

/-- 区域が重なる並行な二つの子の一方 `q` の前提に、もう一方 `p` が提案する要件 `r` を足して、`p` の後に来るように割り直すと、
割り方の費用は真に下がる。子の費用は変わらない（`Task.Plan.childCost_after`）。`q` はリファクタリングでない子に限る。
リファクタリングは、ほかの子の待つリファクタリングとして指されているので、置き換えるとその順番が切れるため。 -/
theorem Task.Plan.splitCost_replace_after_lt (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) (a : Artifact) {i p q : Task.Plan} {r : Requirement}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hr : r ∈ p.requirements)
    (hq : ¬q.task.Refactoring) (hjus : 0 < c.justify) :
    (i.replace q (q.after r)).splitCost c automated upper a < i.splitCost c automated upper a := by
  classical
  let f : Task.Plan → Task.Plan := fun x => if x = q then q.after r else x
  have hreq : ∀ x, (f x).task.requirements = x.task.requirements := fun x => by
    simp only [f]; split <;> (subst_vars; rfl)
  have hpre : ∀ y, ∀ s ∈ y.task.prerequisites, s ∈ (f y).task.prerequisites := fun y s hmem => by
    simp only [f]; split
    · subst_vars; exact List.mem_cons_of_mem _ hmem
    · exact hmem
  have hwf : ∀ y, (f y).waitsFor = y.waitsFor := fun y => by
    simp only [f]; split <;> (subst_vars; rfl)
  refine Task.Plan.splitCost_lt_of_ordered c automated upper a (f := f) rfl (fun x _ => ?_) (fun x _ => ?_)
    (fun x _ y _ h => ?_) hs hc ?_ hjus
  · simp only [f]; split
    · subst_vars; exact Nat.le_of_eq (Task.Plan.childCost_after c automated upper a _ r)
    · exact Nat.le_refl _
  · simp only [f]; split <;> (subst_vars; rfl)
  · rcases h with ⟨s, hs1, hs2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨s, hpre y s hs1, (hreq x).symm ▸ hs2⟩
    · have hne : x ≠ q := fun h => hq (h ▸ h1)
      have hfx : f x = x := ite_eq_right hne
      exact .inr ⟨by rw [hfx]; exact h1, by rw [hfx, hwf]; exact h2⟩
  · have hfq : f q = q.after r := ite_eq_left rfl
    exact .inl ⟨r, by rw [hfq]; exact List.mem_cons_self, (hreq p).symm ▸ hr⟩

/-- 区域が重なる並行な二つの子の一方 `q` を、もう一方のリファクタリング `p` を待つように割り直すと、割り方の費用は真に下がる。
子の費用は大きくならない（`Task.Plan.childCost_waitOn_le`）。リファクタリングは要件を提案しないので、前提に要件を足す形では待たせられない。 -/
theorem Task.Plan.splitCost_replace_waitOn_lt (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) (a : Artifact) {i p q : Task.Plan}
    (hs : List.Sublist [p, q] i.children ∨ List.Sublist [q, p] i.children) (hc : i.Conflicts p q) (hp : p.task.Refactoring)
    (hq : ¬q.task.Refactoring) (hjus : 0 < c.justify) :
    (i.replace q (p.waitOn q)).splitCost c automated upper a < i.splitCost c automated upper a := by
  classical
  let f : Task.Plan → Task.Plan := fun x => if x = q then p.waitOn q else x
  have htask : ∀ x, (f x).task = x.task := fun x => by
    simp only [f]; split <;> (subst_vars; rfl)
  have hwf : ∀ y, ∀ w ∈ y.waitsFor, w ∈ (f y).waitsFor := fun y w hw => by
    simp only [f]; split
    · subst_vars; exact List.mem_cons_of_mem _ hw
    · exact hw
  refine Task.Plan.splitCost_lt_of_ordered c automated upper a (f := f) rfl (fun x _ => ?_) (fun x _ => by rw [htask])
    (fun x _ y _ h => ?_) hs hc ?_ hjus
  · simp only [f]; split
    · subst_vars; exact Task.Plan.childCost_waitOn_le c automated upper a hp _
    · exact Nat.le_refl _
  · rcases h with h | ⟨h1, h2⟩
    · exact .inl (by rw [htask, htask]; exact h)
    · have hne : x ≠ q := fun h => hq (h ▸ h1)
      have hfx : f x = x := ite_eq_right hne
      exact .inr ⟨by rw [hfx]; exact h1, by rw [hfx]; exact hwf y x h2⟩
  · have hne : p ≠ q := fun h => hq (h ▸ hp)
    have hfp : f p = p := ite_eq_right hne
    have hfq : f q = p.waitOn q := ite_eq_left rfl
    rw [hfp, hfq]
    exact .inr ⟨hp, List.mem_cons_self⟩

/-! ## 見込みと実績

割り方の費用は割る時点の見込みで、子の PR で初めて分かることもある。子の PR を、作った時点の断面で見込んだ子の費用と、
逸脱の種類ごとに比べる。費用の単位は種類ごとに違う（理由を書いて読む費用、区域を読む費用、人が確かめる費用）ので、足して比べない。
写し・ブランチの逸脱・確かめない理由は、割り方の見込みに入らないので比べない。既定の形から外れるかは Issue の性質で、
PR では変わらないので比べない。 -/

/-- PR が実際に引き受けた作業。Issue の作業の変更要件を、PR が引き受けた変更要件に置き換えたもの。 -/
def PullRequest.undertaken (p : PullRequest) : Task :=
  { p.task with kind := .change p.changeRequest }

/-- 人が確かめた費用（実績）。PR が実際に加えた振る舞いの組み合わせのうち、外から見える振る舞いのものと、PR の CI の証拠が含まないものを、人が確かめる費用の和。
見込み（`Task.checkCost`）と同じ証拠 `p.ci.results` で測るので、見込みとの差は、加えた振る舞いが見込みと違ったかを表す。
割る時点の自動の証拠は、このモデルに残らないので使わない。 -/
noncomputable def PullRequest.checkedCost (c : Developer) (p : PullRequest) : Nat :=
  p.undertaken.checkCost c p.ci.results p.base

/-- 範囲を変えていない PR では、人が確かめた費用は見込みのとおりである。加えた振る舞いは、Issue の変更要件で決まるため。 -/
theorem PullRequest.checkedCost_of_not_rescoped (c : Developer) {p : PullRequest} (h : ¬p.Rescoped) :
    p.checkedCost c = p.task.checkCost c p.ci.results p.base := by
  have he : p.changeRequest = p.issue.changeRequest := Classical.not_not.mp h
  have ht : p.undertaken.changeRequest = p.task.changeRequest := by
    simp [PullRequest.undertaken, Task.changeRequest, he, Issue.changeRequest, PullRequest.task]
  simp [PullRequest.checkedCost, Task.checkCost, Task.addedBehaviors, ht]

/-- 子の PR が見込みを外れた。作った時点の断面で見込まなかった逸脱を持つ。
- 範囲を変えた。割り方は、Issue の変更要件のとおりに作ることを見込むため。人が確かめる費用が見込みと違うのも、ここに入る
  （`PullRequest.unforeseen_of_checkedCost_ne`）。
- 区域の外に触れたが、区域の外に触れる見込み（`Task.ForcedOutOfZone`）はなかった。
- 見積もりを超えたが、見積もりを超える見込み（`Task.Plan.OverrunExpected`）はなかった。 -/
def PullRequest.Unforeseen (c : Developer) (p : PullRequest) : Prop :=
  p.Rescoped ∨ (p.OutOfZone ∧ ¬p.task.ForcedOutOfZone p.base) ∨
    (p.OverEstimate c ∧ ¬p.issue.taskPlan.OverrunExpected c p.base)

/-- 人が確かめた費用が見込みと違えば、子の PR は見込みを外れた。 -/
theorem PullRequest.unforeseen_of_checkedCost_ne (c : Developer) {p : PullRequest}
    (h : p.checkedCost c ≠ p.task.checkCost c p.ci.results p.base) : p.Unforeseen c :=
  .inl fun hr => h (PullRequest.checkedCost_of_not_rescoped c (Classical.not_not.mpr hr))

/-- 割り直しを重ねても、割り直しである。親の作業と健全さは同じ相手のまま、済んだ子は残り続け、辞書式に悪くならないため。 -/
theorem Task.Plan.Resplit.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j k : Task.Plan} (hij : i.Resplit c automated upper a merged j)
    (hjk : j.Resplit c automated upper a merged k) : i.Resplit c automated upper a merged k :=
  ⟨⟨hjk.1.1.trans hij.1.1, hjk.1.2⟩, fun p hp hd => hjk.2.1 p (hij.2.1 p hp hd) hd, hjk.2.2.trans hij.2.2⟩

/-- 健全な割り方には、どの割り直しより辞書式に悪くない割り直しがある。外の巻き込み、中の巻き込み、割り方の費用の順に、
最小のものを選べばよい。見込みが外れたときに求める割り直し（`ProjectManager.Norm.reconsidered`）が、
いつも手当てで満たせることの裏づけになる。 -/
theorem Task.Plan.exists_resplit_best (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    ∃ j, i.Resplit c automated upper a merged j ∧
      ∀ k, j.Resplit c automated upper a merged k → j.SplitNoWorse c automated upper a k := by
  have hi : i.Resplit c automated upper a merged i :=
    ⟨Task.Plan.splitRival_self h, fun _ hp _ => hp, Task.Plan.SplitNoWorse.refl c automated upper a i⟩
  obtain ⟨_, ⟨j1, hj1, rfl⟩, ho⟩ := exists_least
    (P := fun n => ∃ j, i.Resplit c automated upper a merged j ∧ j.outerReach a = n) ⟨_, i, hi, rfl⟩
  obtain ⟨_, ⟨j2, ⟨hj2, hj2o⟩, rfl⟩, hn⟩ := exists_least
    (P := fun n => ∃ j, (i.Resplit c automated upper a merged j ∧ j.outerReach a = j1.outerReach a) ∧
      j.innerReach = n) ⟨_, j1, ⟨hj1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨j, ⟨⟨hj, hjo⟩, hjn⟩, rfl⟩, hm⟩ := exists_least
    (P := fun m => ∃ j, ((i.Resplit c automated upper a merged j ∧ j.outerReach a = j1.outerReach a) ∧
      j.innerReach = j2.innerReach) ∧ j.splitCost c automated upper a = m) ⟨_, j2, ⟨⟨hj2, hj2o⟩, rfl⟩, rfl⟩
  refine ⟨j, hj, fun k hk => ?_⟩
  have hik := hj.trans hk
  have h1 := hk.outerReach_le
  have h2 := ho _ ⟨k, hik, rfl⟩
  have hko : k.outerReach a = j1.outerReach a := by omega
  have h3 := hk.innerReach_le (by omega)
  have h4 := hn _ ⟨k, ⟨hik, hko⟩, rfl⟩
  have hkn : k.innerReach = j2.innerReach := by omega
  have h5 := hm _ ⟨k, ⟨⟨hik, hko⟩, hkn⟩, rfl⟩
  exact ⟨by show j.outerReach a ≤ k.outerReach a; omega,
    fun _ => ⟨by show j.innerReach ≤ k.innerReach; omega, fun _ => h5⟩⟩

/-- 健全な割り方には、それより費用が真に小さくなる割り直しを持たない割り直しがある。辞書式に最小の割り直しを選べばよい。
その割り直しをさらに割り直しても、外と中の巻き込みは同じままで、費用は小さくならないため。 -/
theorem Task.Plan.exists_resplit_least (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    ∃ j, i.Resplit c automated upper a merged j ∧
      ¬∃ k, j.Resplit c automated upper a merged k ∧
        k.splitCost c automated upper a < j.splitCost c automated upper a := by
  obtain ⟨j, hj, hb⟩ := Task.Plan.exists_resplit_best c automated upper h
  refine ⟨j, hj, fun ⟨k, hk, hlt⟩ => ?_⟩
  have h1 := hb k hk
  have ho : k.outerReach a = j.outerReach a := Nat.le_antisymm hk.outerReach_le h1.1
  have hn : k.innerReach = j.innerReach := Nat.le_antisymm (hk.innerReach_le ho) (h1.2 ho).1
  have := (h1.2 ho).2 hn
  simp only [NoWorse] at this
  omega

end Knowledge.Development
