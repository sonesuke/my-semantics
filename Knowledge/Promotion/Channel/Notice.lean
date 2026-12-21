import Knowledge.Promotion.Channel.Model

/-! # 一つの告知を出してから取り消すまで -/

namespace Knowledge.Promotion

/-- 同じチャネルの同じ内容についての掲載と取消。内容が変われば別の履歴で狭く始める。 -/
structure Notice where
  scope : Nat -- どこまで届くか
  posted : Bool -- 掲載なら真、取消なら偽

namespace Notice

variable {ds : List Notice} {k : Nat}

/-- 今の掲載。古い順に並べた履歴のうち、その範囲まで届いた最後の変更を見る。 -/
def LiveAt (ds : List Notice) (k : Nat) : Prop :=
  ∃ d, ds.reverse.find? (fun d => decide (k ≤ d.scope)) = some d ∧ d.posted = true

/-- 一度でも知らせた相手。掲載物の寿命とは切り離して記録する。 -/
def Informed {w : Nat} (ds : List Notice) (c : Channel w) (r : Recipient w) : Prop :=
  ∃ d ∈ ds, d.posted = true ∧ c.Reaches d.scope r

/-- 後にどのような変更を積んでも知った人は残る。 -/
theorem Informed.append {w : Nat} {c : Channel w} {r : Recipient w}
    (h : Informed ds c r) (later : List Notice) : Informed (ds ++ later) c r := by
  obtain ⟨d, hd, hp, hr⟩ := h
  exact ⟨d, List.mem_append_left _ hd, hp, hr⟩

/-- 同じ範囲で取り消せば掲載は消えるが、そこで知らせた相手は残る。 -/
theorem cancel {w : Nat} {c : Channel w} {r : Recipient w} (hr : c.Reaches k r) :
    let history := ds ++ [Notice.mk k true, Notice.mk k false]
    ¬LiveAt history k ∧ Informed history c r := by
  refine ⟨?_, ⟨⟨k, true⟩, by simp, rfl, hr⟩⟩
  simp [LiveAt]

/-- この範囲に届いた前回の変更より後で、同じ掲載状態を狭く試した。 -/
def TriedNarrower (pre : List Notice) (d : Notice) : Prop :=
  ∃ before trial mid, pre = before ++ trial :: mid ∧ trial.scope < d.scope ∧
    (∀ e ∈ mid, e.scope < d.scope) ∧ trial.posted = d.posted

/-- デプロイと同じく、掲載の有無が変わるときだけ、直前の狭い範囲での試しを求める。 -/
def Staged (ds : List Notice) : Prop :=
  Discipline.Accepts (fun history : List Notice =>
    ∀ pre d post, history = pre ++ d :: post → 0 < d.scope →
      (LiveAt pre d.scope ↔ d.posted = false) → TriedNarrower pre d) ds

/-- 最初の掲載を広く始められない。 -/
theorem Staged.first {post : List Notice} (h : Staged (⟨k, true⟩ :: post)) : k = 0 := by
  apply Classical.byContradiction
  intro hk
  have tried := h [] ⟨k, true⟩ post rfl (Nat.pos_of_ne_zero hk) (by simp [LiveAt])
  simp [TriedNarrower] at tried

/-- 広い範囲に届く変更の直後には、それ以前の試しを使い回せない。 -/
theorem not_tried_after_wide {d e : Notice} (wide : d.scope ≤ e.scope) :
    ¬TriedNarrower (ds ++ [e]) d := by
  rintro ⟨before, trial, mid, eq, lt, all, _⟩
  rcases List.eq_nil_or_concat mid with rfl | ⟨xs, x, rfl⟩
  · obtain ⟨_, he⟩ := List.append_inj' eq rfl
    cases he
    exact Nat.not_lt.mpr wide lt
  · have last : ds ++ [e] = (before ++ trial :: xs) ++ [x] := by simpa using eq
    obtain ⟨_, he⟩ := List.append_inj' last rfl
    cases he
    exact Nat.not_lt.mpr wide (all _ (by simp))

/-- 検算。狭く出し、広げ、狭く取り消し、広く取り消せる。 -/
example : Staged [⟨0, true⟩, ⟨1, true⟩, ⟨0, false⟩, ⟨1, false⟩] := by
  intro pre d post eq wide _
  match pre with
  | [] => simp at eq; obtain ⟨rfl, _⟩ := eq; contradiction
  | [_] => simp at eq; obtain ⟨rfl, rfl, _⟩ := eq; exact ⟨[], ⟨0, true⟩, [], rfl, by decide, by simp, rfl⟩
  | [_, _] => simp at eq; obtain ⟨_, _, rfl, _⟩ := eq; contradiction
  | [a, b, _] =>
    simp at eq
    obtain ⟨_, _, rfl, rfl, _⟩ := eq
    exact ⟨[a, b], ⟨0, false⟩, [], rfl, by decide, by simp, rfl⟩
  | _ :: _ :: _ :: _ :: _ => simp at eq

end Notice
end Knowledge.Promotion
