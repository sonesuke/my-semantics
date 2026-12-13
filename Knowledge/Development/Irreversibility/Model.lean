import Knowledge.Development.Task.Model

/-! # 不可逆性のモデル

変化には、間違えたときに戻すのが高いもの、戻せないものがある（取り返しのつかなさ）。外から見える振る舞いの変化は、
本番に出ると、利用者の操作やデータが残るので、戻せない。作業一つについて、その変化を、作業を始める時点の断面から見込む
（外の巻き込み）。割り方を比べるときの使い方は、割り方の側に置く（`Task.Plan.SplitNoWorse`）。 -/

namespace Knowledge.Development

/-! ## 振る舞いの変化 -/

/-- 振る舞いの変化。操作の名前で前後を対応づけ、加える・除く・変えるに分ける。
ガードが変わるのも、振る舞いを変えること（`modify`）である（`Behavior.changes_replace`）。ガードを狭めれば確かめる組はただ減る
（`Behavior.cases_restrict`）ので、ガードの変化を数えないと、確かめる組を減らす変化が、変化として見えなくなる。
外から見える振る舞いのガードを変えれば、外から見える変化として数えられる（`Behavior.changes_replace_exposed`）。 -/
inductive Behavior.Change where
  | add (b : Behavior)              -- 加える（前に同じ名前の振る舞いがない）
  | remove (b : Behavior)           -- 除く（後に同じ名前の振る舞いがない）
  | modify (old new : Behavior)     -- 変える（同じ名前の振る舞いのガードか期待値か因子か引数の因子が変わる）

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

/-- 名前が重ならない並びどうしでは、変化は、名前ごとに高々一つである。一つの操作が、加えて除かれたり、二通りに変わったりしない。 -/
theorem Behavior.changes_names_nodup {before after : List Behavior}
    (hb : (before.map (·.name)).Nodup) (ha : (after.map (·.name)).Nodup) :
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
ガードだけが違う振る舞いに替えても、変える（`modify`）に数えられる。 -/
theorem Behavior.changes_replace {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : ((l₁ ++ b :: l₂).map (·.name)).Nodup) (hn : b'.name = b.name) (hne : b' ≠ b) :
    Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂) = [.modify b b'] := by
  have hx : ∀ x ∈ l₁ ++ l₂, x.name ≠ b.name := by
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

/-- 名前が重ならない並びで、振る舞いのガードを絞り、もとと違う振る舞いになれば、変化は、それを変える（`modify`）一つだけである。 -/
theorem Behavior.changes_restrict {l₁ l₂ : List Behavior} {b : Behavior} {P : Factor.Case b.factors → Prop}
    (hd : ((l₁ ++ b :: l₂).map (·.name)).Nodup) (hne : b.restrict P ≠ b) :
    Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b.restrict P :: l₂) = [.modify b (b.restrict P)] :=
  Behavior.changes_replace hd rfl hne

open Classical in
/-- 名前が重ならない並びで、外から見える振る舞いを同じ名前の別の振る舞いに替えると、その変化は外から見える。
ガードだけを変えても、外の巻き込みに数えられる。 -/
theorem Behavior.changes_replace_exposed {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : ((l₁ ++ b :: l₂).map (·.name)).Nodup) (hn : b'.name = b.name) (hne : b' ≠ b) (he : b.Exposed) :
    (Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂)).filter (fun x => decide x.Exposed) = [.modify b b'] := by
  rw [Behavior.changes_replace hd hn hne]
  simp [Behavior.Change.Exposed, he]

/-! ## 作業一つの外の巻き込み -/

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

end Knowledge.Development
