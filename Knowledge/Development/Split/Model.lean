import Knowledge.Development.Task.Model
import Knowledge.Development.Developer.Model
import Knowledge.Development.PullRequest.Model

/-! # 割り方のモデル

Issue の割り方（計画の子の分け方）は、子の PR で人が払う認知負荷を決める。割り方が下手だと、子の PR に逸脱が増え、
人が確かめる検証の費用が重なる。そこで、割り方の費用を、子ごとの、人が確かめる費用と逸脱の費用の和とする。
割り方を比べるには、子の PR が出る前に測れなければならないので、どちらも割る時点の断面から見込む。

二つの費用は、逆を向くことがある。一つの操作をレイヤーで割ると、子は区域に沿うので区域の外に触れにくいが、
子の要件は内部の言葉になり、既定の形から外れる（`Task.GoodForm`）。操作そのものは、それを仕様に加える子でしか確かめられない。
操作の単位で割ると、その逆になる。どちらか一方だけを数えると、割り方を見誤る。

割り方が正しいか（`Task.Plan.HealthyAt`）は条件の段で問う。うまいかは、同じ親の、別の健全な割り方と費用で比べる程度である。 -/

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
/-- 人が確かめる費用（見込み）。仕様に加える振る舞いの組み合わせのうち、自動の証拠が含まないものを、人が確かめる費用の和。
自動の証拠が含む組み合わせは、何度確かめても人の負荷にならないので数えない。 -/
noncomputable def Task.checkCost (c : Developer) (automated : List Evidence) (a : Artifact) (t : Task) : Nat :=
  ((t.addedBehaviors a).map fun b =>
    (((Factor.cases b.factors).filter fun x => decide ¬Evidence.Covers automated b x).map (c.check b)).sum).sum

/-- 自動の証拠が、仕様に加える振る舞いのどの組み合わせも含めば、人が確かめる費用は 0 である。 -/
theorem Task.checkCost_eq_zero_of_covers (c : Developer) {automated : List Evidence} {a : Artifact} {t : Task}
    (h : ∀ b ∈ t.addedBehaviors a, ∀ x, Evidence.Covers automated b x) : t.checkCost c automated a = 0 := by
  unfold Task.checkCost
  refine List.sum_eq_zero_iff_forall_eq_nat.mpr fun n hn => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  rw [List.filter_eq_nil_iff.mpr (by simpa using fun x _ => h b hb x)]
  rfl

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

/-- 割り方の費用（見込み）。計画の子ごとの費用の和。割る時点の断面 `a` から見込むので、子の PR が出る前に、割り方どうしを比べられる。 -/
noncomputable def Task.Plan.splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (i : Task.Plan) : Nat :=
  (i.children.map (·.childCost c automated upper a)).sum

/-- 子の費用は、割り方の費用に含まれる。 -/
theorem Task.Plan.childCost_le_splitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) {i p : Task.Plan} (hp : p ∈ i.children) :
    p.childCost c automated upper a ≤ i.splitCost c automated upper a :=
  Knowledge.InformationArchitecture.le_sum_of_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- 正しく、設計ルールに適合する断面では、リファクタリングの子の費用は、区域のエントロピーである。振る舞いを加えず、区域の外に触れず、
見積もりの超過も既定の形も問われず、区域の乱れを読む費用だけがかかるため。 -/
theorem Task.Plan.childCost_of_refactoring (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {p : Task.Plan} (h : p.task.Refactoring) (hc : a.Correct) (hf : a.Conforms) :
    p.childCost c automated upper a = a.entropy c p.task.zone := by
  simp [Task.Plan.childCost, Task.checkCost_of_refactoring c automated h a,
    Task.Plan.deviationCost_of_refactoring c upper h hc hf, Task.Plan.refactoringCost, h]

/-! ## 割り方のうまさ

割り方が正しいか（`Task.Plan.HealthyAt`）は二択でしか言えない。うまさには、割る費用と、逸脱・人が確かめる費用のあいだにトレードオフがあり、
線を引くと恣意的になるので、程度として持つ。同じ親の、別の健全な割り方と、割り方の費用で比べる。
ソースの適合（条件）と、読む費用・エントロピー（`Artifact.entropy`、程度）の関係と同じ形である。 -/

/-- 比べる相手の割り方。同じ親の作業（根の `task`、つまり親の要件）を、断面 `a` で健全に割る計画。
待つリファクタリングと子の分け方は、割り方の一部なので、違ってよい。 -/
def Task.Plan.SplitRival (a : Artifact) (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  j.task = i.task ∧ j.HealthyAt a merged

/-- 最小の割り方の費用。比べる相手の割り方の費用のうち、最小のもの。相手がなければ、今の費用とする。 -/
noncomputable def Task.Plan.leastSplitCost (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  open Classical in
  if h : ∃ n, ∃ j, i.SplitRival a merged j ∧ j.splitCost c automated upper a = n then
    Classical.choose (exists_least h)
  else i.splitCost c automated upper a

/-- 割り方のエントロピー。割り方の費用が、同じ親で達成できる最小の費用を超える分。 -/
noncomputable def Task.Plan.splitEntropy (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    (a : Artifact) (merged : Task.Plan → Prop) (i : Task.Plan) : Nat :=
  i.splitCost c automated upper a - i.leastSplitCost c automated upper a merged

/-- 最小の割り方の費用は、比べる相手のどれの費用より大きくない。 -/
theorem Task.Plan.leastSplitCost_le (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.SplitRival a merged j) :
    i.leastSplitCost c automated upper a merged ≤ j.splitCost c automated upper a := by
  have h : ∃ n, ∃ j, i.SplitRival a merged j ∧ j.splitCost c automated upper a = n := ⟨_, j, hj, rfl⟩
  simp only [Task.Plan.leastSplitCost, h, dite_true]
  exact (Classical.choose_spec (exists_least h)).2 _ ⟨j, hj, rfl⟩

/-- 最小の割り方の費用は、比べる相手のどれかの費用である。 -/
theorem Task.Plan.leastSplitCost_attained (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : ∃ j, i.SplitRival a merged j) :
    ∃ j, i.SplitRival a merged j ∧ j.splitCost c automated upper a = i.leastSplitCost c automated upper a merged := by
  obtain ⟨j, hj⟩ := h
  have h' : ∃ n, ∃ j, i.SplitRival a merged j ∧ j.splitCost c automated upper a = n := ⟨_, j, hj, rfl⟩
  simp only [Task.Plan.leastSplitCost, h', dite_true]
  exact (Classical.choose_spec (exists_least h')).1

/-- 健全な割り方は、自分自身と比べられる。 -/
theorem Task.Plan.splitRival_self {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    i.SplitRival a merged i :=
  ⟨rfl, h⟩

/-- 健全な割り方では、割り方のエントロピーが 0 であることと、同じ親のどの健全な割り方と比べても費用が大きくないことは一致する。 -/
theorem Task.Plan.splitEntropy_eq_zero_iff (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    i.splitEntropy c automated upper a merged = 0 ↔
      ∀ j, i.SplitRival a merged j → NoWorse (Task.Plan.splitCost c automated upper a) i j := by
  constructor
  · intro he j hj
    have := Task.Plan.leastSplitCost_le c automated upper hj
    unfold Task.Plan.splitEntropy at he
    show i.splitCost c automated upper a ≤ j.splitCost c automated upper a
    omega
  · intro hm
    obtain ⟨j, hj, he⟩ := Task.Plan.leastSplitCost_attained c automated upper ⟨i, Task.Plan.splitRival_self h⟩
    have := hm j hj
    simp only [NoWorse] at this
    unfold Task.Plan.splitEntropy
    omega

/-- 同じ親に、より費用の小さい健全な割り方があれば、割り方のエントロピーは正である。 -/
theorem Task.Plan.splitEntropy_pos_of_cheaper (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan} (hj : i.SplitRival a merged j)
    (hlt : j.splitCost c automated upper a < i.splitCost c automated upper a) :
    0 < i.splitEntropy c automated upper a merged := by
  have := Task.Plan.leastSplitCost_le c automated upper hj
  unfold Task.Plan.splitEntropy
  omega

/-! ## リファクタリングを先に置く費用

エントロピーがある区域に k 個の変更の子が触れるとき、先頭にリファクタリングを足して k 個がそれを待つと、
k 個の子はそれぞれ区域の乱れを読まずに済み、代わりにリファクタリングの子が一度だけ読む。
割り方の費用は、区域のエントロピーの (k - 1) 倍だけ下がる。`Issue.RefactoringFirst` の費用の裏づけである。 -/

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

/-- 先にリファクタリングを置いた割り方の費用。区域 `z` にエントロピー `e` がある断面で、区域 `z` に触れる、どのリファクタリングも
待たない変更の子 `ks`（k 個）に、区域 `z` のリファクタリング `r` を待たせて先頭に足すと、割り方の費用は、
k 個の子がそれぞれ読んでいた `e` が消え、`r` が読む `e` が一つ加わる。 -/
theorem Task.Plan.splitCost_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring) :
    (i.refactorFirst r ks os).splitCost c automated upper a + ks.length * a.entropy c z =
      i.splitCost c automated upper a + a.entropy c z := by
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
  simp only [Task.Plan.splitCost, Task.Plan.refactorFirst, hi, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, hrc]
  omega

/-- 区域にエントロピーがあり、そこに触れる変更の子が二つ以上あれば、先にリファクタリングを置くと、割り方の費用は真に下がる。 -/
theorem Task.Plan.splitCost_refactorFirst_lt (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r : Task.Plan} {ks os : List Task.Plan} {z : Map.Zone}
    (hi : i.children = ks ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (h2 : 2 ≤ ks.length) (he : 0 < a.entropy c z) :
    (i.refactorFirst r ks os).splitCost c automated upper a < i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz hk
  have : 2 * a.entropy c z ≤ ks.length * a.entropy c z := Nat.mul_le_mul_right _ h2
  omega

/-- 区域に触れる変更の子が一つだけなら、先にリファクタリングを置いても、割り方の費用は変わらない。
その子が読む乱れを、リファクタリングの子が代わりに読むだけになるため。先にリファクタリングを置かない理由の、費用の裏づけになる。 -/
theorem Task.Plan.splitCost_refactorFirst_single (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {i r p : Task.Plan}
    {os : List Task.Plan} {z : Map.Zone} (hi : i.children = [p] ++ os) (hr : r.task.Refactoring) (hrz : r.task.zone = z)
    (hp : ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring) :
    (i.refactorFirst r [p] os).splitCost c automated upper a = i.splitCost c automated upper a := by
  have h := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz (by simpa using hp)
  simp only [List.length_singleton, Nat.one_mul] at h
  omega

/-! ## 割り直し

リファクタリングは、振る舞いを変えずに、読む費用を下げる。割り直しは、その Issue の木の版である。
親の要件（根の `task`）を変えずに、子の分け方と、子が待つリファクタリングを書き換え、健全さを保ったまま、割り方の費用を大きくしない。
先にリファクタリングを置くこと（`Task.Plan.refactorFirst`）は、その代表例である。 -/

/-- 割り直し。割り方 `i` を `j` に書き換えることが、親の作業を変えず（同じ親の健全な割り方、`Task.Plan.SplitRival`）、
済んだ子を残し、割り方の費用を大きくしない。すでに取り込まれた子は取り消せないので、書き換えられるのは済んでいない子だけである。 -/
def Task.Plan.Resplit (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context) (a : Artifact)
    (merged : Task.Plan → Prop) (i j : Task.Plan) : Prop :=
  i.SplitRival a merged j ∧ (∀ p ∈ i.children, p.DoneAt a merged → p ∈ j.children) ∧
    NoWorse (Task.Plan.splitCost c automated upper a) j i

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

/-- 同じ親の健全な割り方どうしは、最小の割り方の費用が等しい。比べる相手は、親の作業だけで決まるため。 -/
theorem Task.Plan.leastSplitCost_eq_of_rival (c : Developer) (automated : List Evidence)
    (upper : DomainModeling.Context) {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (hj : i.SplitRival a merged j) :
    j.leastSplitCost c automated upper a merged = i.leastSplitCost c automated upper a merged := by
  have hr : ∀ k, j.SplitRival a merged k ↔ i.SplitRival a merged k := fun k => by
    simp [Task.Plan.SplitRival, hj.1]
  obtain ⟨ki, hki, hci⟩ := Task.Plan.leastSplitCost_attained c automated upper ⟨j, hj⟩
  obtain ⟨kj, hkj, hcj⟩ :=
    Task.Plan.leastSplitCost_attained c automated upper ⟨j, Task.Plan.splitRival_self hj.2⟩
  have h1 := Task.Plan.leastSplitCost_le c automated upper ((hr ki).mpr hki)
  have h2 := Task.Plan.leastSplitCost_le c automated upper ((hr kj).mp hkj)
  omega

/-- 割り直しで、割り方のエントロピーは増えない。最小の割り方の費用は変わらず、割り方の費用が大きくならないため。 -/
theorem Task.Plan.Resplit.splitEntropy_le {c : Developer} {automated : List Evidence}
    {upper : DomainModeling.Context} {a : Artifact} {merged : Task.Plan → Prop} {i j : Task.Plan}
    (h : i.Resplit c automated upper a merged j) :
    j.splitEntropy c automated upper a merged ≤ i.splitEntropy c automated upper a merged := by
  have := Task.Plan.leastSplitCost_eq_of_rival c automated upper h.1
  have h2 : j.splitCost c automated upper a ≤ i.splitCost c automated upper a := h.2.2
  unfold Task.Plan.splitEntropy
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

/-- 先にリファクタリングを置くことは、割り直しである。区域 `z` に触れる、どのリファクタリングも待たない、済んでいない変更の子が
一つ以上あれば、`r` を待たせて先頭に足しても、親の要件と健全さは保たれ、済んだ子は残り、割り方の費用は大きくならない
（二つ以上なら真に下がる、`Task.Plan.splitCost_refactorFirst_lt`）。 -/
theorem Task.Plan.resplit_refactorFirst (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} (hc : a.Correct) (hf : a.Conforms) {merged : Task.Plan → Prop} {i r : Task.Plan}
    {ks os : List Task.Plan} {z : Map.Zone} (hi : i.children = ks ++ os) (h : i.HealthyAt a merged)
    (hr : r.task.Refactoring) (hrz : r.task.zone = z) (hrb : ¬r.BlockedAt a merged)
    (hk : ∀ p ∈ ks, ¬p.task.Refactoring ∧ p.task.zone = z ∧ ¬∃ w ∈ p.waitsFor, w.task.Refactoring)
    (hkd : ∀ p ∈ ks, ¬p.DoneAt a merged) (h1 : ks ≠ []) :
    i.Resplit c automated upper a merged (i.refactorFirst r ks os) := by
  refine ⟨⟨rfl, Task.Plan.refactorFirst_healthyAt hi h hr hrb fun p hp => (hk p hp).1⟩, ?_, ?_⟩
  · intro p hp hd
    rw [hi, List.mem_append] at hp
    rcases hp with hp | hp
    · exact absurd hd (hkd p hp)
    · simp [Task.Plan.refactorFirst, hp]
  have he := Task.Plan.splitCost_refactorFirst c automated upper hc hf hi hr hrz hk
  have : 1 * a.entropy c z ≤ ks.length * a.entropy c z :=
    Nat.mul_le_mul_right _ (List.length_pos_iff.mpr h1)
  show (i.refactorFirst r ks os).splitCost c automated upper a ≤ i.splitCost c automated upper a
  omega

/-! ## 見込みと実績

割り方の費用は割る時点の見込みで、子の PR で初めて分かることもある。子の PR を、作った時点の断面で見込んだ子の費用と、
逸脱の種類ごとに比べる。費用の単位は種類ごとに違う（理由を書いて読む費用、区域を読む費用、人が確かめる費用）ので、足して比べない。
写し・ブランチの逸脱・確かめない理由は、割り方の見込みに入らないので比べない。既定の形から外れるかは Issue の性質で、
PR では変わらないので比べない。 -/

/-- PR が実際に引き受けた作業。Issue の作業の変更要件を、PR が引き受けた変更要件に置き換えたもの。 -/
def PullRequest.undertaken (p : PullRequest) : Task :=
  { p.task with kind := .change p.changeRequest }

/-- 人が確かめた費用（実績）。PR が実際に加えた振る舞いの組み合わせのうち、PR の CI の証拠が含まないものを、人が確かめる費用の和。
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

/-- 割り直しを重ねても、割り直しである。親の作業と健全さは同じ相手のまま、済んだ子は残り続け、費用は大きくならないため。 -/
theorem Task.Plan.Resplit.trans {c : Developer} {automated : List Evidence} {upper : DomainModeling.Context}
    {a : Artifact} {merged : Task.Plan → Prop} {i j k : Task.Plan} (hij : i.Resplit c automated upper a merged j)
    (hjk : j.Resplit c automated upper a merged k) : i.Resplit c automated upper a merged k :=
  ⟨⟨hjk.1.1.trans hij.1.1, hjk.1.2⟩, fun p hp hd => hjk.2.1 p (hij.2.1 p hp hd) hd,
    Nat.le_trans hjk.2.2 hij.2.2⟩

/-- 健全な割り方には、それより費用が真に小さくなる割り直しを持たない割り直しがある。割り直しの費用のうち最小のものを選べばよい。
見込みが外れたときに求める割り直し（`ProjectManager.Norm.reconsidered`）が、いつも手当てで満たせることの裏づけになる。 -/
theorem Task.Plan.exists_resplit_least (c : Developer) (automated : List Evidence) (upper : DomainModeling.Context)
    {a : Artifact} {merged : Task.Plan → Prop} {i : Task.Plan} (h : i.HealthyAt a merged) :
    ∃ j, i.Resplit c automated upper a merged j ∧
      ¬∃ k, j.Resplit c automated upper a merged k ∧
        k.splitCost c automated upper a < j.splitCost c automated upper a := by
  have hi : i.Resplit c automated upper a merged i :=
    ⟨Task.Plan.splitRival_self h, fun _ hp _ => hp, Nat.le_refl _⟩
  obtain ⟨m, ⟨j, hj, rfl⟩, hm⟩ := exists_least
    (P := fun n => ∃ j, i.Resplit c automated upper a merged j ∧ j.splitCost c automated upper a = n) ⟨_, i, hi, rfl⟩
  exact ⟨j, hj, fun ⟨k, hk, hlt⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt (hm _ ⟨k, hj.trans hk, rfl⟩))⟩

end Knowledge.Development
