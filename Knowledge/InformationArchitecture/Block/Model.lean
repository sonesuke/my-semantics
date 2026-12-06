/-! # ブロックの木

人が読むもの（ドキュメントもソースも）は、ブロックの木である。ブロックは、見出しと、中身と、下のブロックの並びを持つ。
ソースは、同じ一つの文章を、人と機械の両方が読むもの。コードは、人には中身として、機械には実行するものとして読まれる。
よく構造化されていることと読む費用をドキュメントとソースで一度だけ定めるため、共通の形としてここに置く。 -/

namespace Knowledge.InformationArchitecture

/-- 読ませるか。ブロックが、読む人に中身を読ませるか。書き手の意図ではなく、文章の形に表れた、ブロック自体の設計意図である。 -/
inductive Block.Intent where
  /-- 中身を読ませる。見出しは、中身の答える問いを示す（道しるべ型）。 -/
  | read
  /-- 中身を読ませない。見出しは、中身を読まずに済むだけのことを言う（要約型）。 -/
  | skip
  deriving DecidableEq

/-- ブロック。見出しと、中身と、下のブロックの並びを持つ。見出しと中身が何であるかは、人が読むものの種類が決める
（ドキュメントの節なら見出しと本文）。読ませるかは、文章の形から読み取れないこともあるので、`Option` にする。 -/
structure Block (H C : Type) where
  heading : H                    -- 見出し
  content : C                    -- 中身
  intent : Option Block.Intent   -- 読ませるか（形から読み取れなければ none）
  children : List (Block H C)    -- 下のブロックの並び

/-! ## リストの和

ブロックの木の読む費用も、地図の探す費用も、並びの費用の和で表す。和についての補題を、ここに一度だけ置く。 -/

/-- 要素ごとに大きくなければ、和も大きくない。 -/
theorem sum_map_le {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- 並びの要素は、並びの和を超えない。 -/
theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

namespace Block

variable {H C : Type}

/-- ブロックと、その下のすべてのブロックを、上から順に並べたもの。 -/
def flatten : Block H C → List (Block H C)
  | ⟨h, c, i, bs⟩ => ⟨h, c, i, bs⟩ :: (bs.attach.map fun ⟨b, _⟩ => flatten b).flatten

/-! ## 読む費用

構造の良さは、新しい量としてではなく、読む費用の差として表す。 -/

/-! ## 要約 -/

/-- `Condenses h x` は「見出し `h` が、`x` を短く言っている」。読む人によらず、文章そのものについて決まる。
読む人が見出しから中身をつかめるかは、読む人の費用（語彙など）が扱う。 -/
opaque Condenses {α : Type} : H → α → Prop

/-- 見出しが一段下を要約している。葉のブロックなら見出しが中身を、下を持つブロックなら見出しが下のブロックの見出しを、短く言っている。
要約は一段下だけを相手にする。大きさや抽象度の揃いは、別のルールにせず、ここに吸収する（よい抽象化）。 -/
def Summarizes (b : Block H C) : Prop :=
  (b.children = [] → Condenses b.heading b.content) ∧
    (b.children ≠ [] → Condenses b.heading (b.children.map (·.heading)))

/-- 見出しで止まれる。読ませないブロックで、見出しが一段下を要約している。
読ませるブロック、要約になっていないブロック、読ませるかが形から読み取れないブロックでは、止まれない。 -/
def Stops (b : Block H C) : Prop :=
  b.intent = some .skip ∧ b.Summarizes

open Classical in
/-- ブロックを読む費用。見出しを読む費用 `hc` と、見出しで止まれないときに中身を読む費用 `cc` と下のブロックを読む費用の和。
書かれた形どおりに読む人の費用である。見出しは必ず読み、止まれるところでだけ止まる。 -/
noncomputable def cost (hc : H → Nat) (cc : C → Nat) : Block H C → Nat
  | ⟨h, c, i, bs⟩ =>
    hc h + if Stops ⟨h, c, i, bs⟩ then 0 else cc c + (bs.attach.map fun ⟨b, _⟩ => cost hc cc b).sum

open Classical in
/-- ブロックを読む費用の式。見出しの費用に、止まれないときだけ、中身と下のブロックの費用を加える。 -/
theorem cost_eq (hc : H → Nat) (cc : C → Nat) (b : Block H C) :
    cost hc cc b = hc b.heading + if b.Stops then 0 else cc b.content + (b.children.map (cost hc cc)).sum := by
  obtain ⟨h, c, i, bs⟩ := b
  rw [cost]
  congr 2
  show _ = cc c + (bs.map (cost hc cc)).sum
  congr 2
  conv => rhs; rw [← List.attach_map_subtype_val bs, List.map_map]
  rfl

open Classical in
/-- 見出しを読む費用は、ブロックを読む費用を超えない。 -/
theorem heading_le_cost (hc : H → Nat) (cc : C → Nat) (b : Block H C) : hc b.heading ≤ cost hc cc b := by
  rw [cost_eq]
  exact Nat.le_add_right _ _

open Classical in
/-- 見出しで止まれるブロックを読む費用は、見出しを読む費用に等しい。 -/
theorem cost_of_stops (hc : H → Nat) (cc : C → Nat) {b : Block H C} (h : b.Stops) : cost hc cc b = hc b.heading := by
  rw [cost_eq, ite_eq_left_iff.mpr (fun hn => absurd h hn), Nat.add_zero]

open Classical in
/-- 見出しで止まれないブロックを読む費用は、見出しと中身と下のブロックを読む費用の和である。 -/
theorem cost_of_not_stops (hc : H → Nat) (cc : C → Nat) {b : Block H C} (h : ¬b.Stops) :
    cost hc cc b = hc b.heading + (cc b.content + (b.children.map (cost hc cc)).sum) := by
  rw [cost_eq, ite_eq_right_iff.mpr (fun hn => absurd hn h)]

open Classical in
/-- 見出しと中身を読む費用がどれも大きくなければ、ブロックを読む費用も大きくない。止まれるかは費用によらないため。 -/
theorem cost_mono {hc hc' : H → Nat} {cc cc' : C → Nat} (hh : ∀ h, hc h ≤ hc' h) (hcc : ∀ c, cc c ≤ cc' c) :
    ∀ b : Block H C, cost hc cc b ≤ cost hc' cc' b
  | ⟨h, c, i, bs⟩ => by
    have ih : ∀ b ∈ bs, cost hc cc b ≤ cost hc' cc' b := fun b hb => by
      have := List.sizeOf_lt_of_mem hb
      exact cost_mono hh hcc b
    rw [cost_eq, cost_eq]
    by_cases hs : Stops (⟨h, c, i, bs⟩ : Block H C)
    · simp only [hs, if_true, Nat.add_zero]; exact hh h
    · simp only [hs, if_false]
      exact Nat.add_le_add (hh h) (Nat.add_le_add (hcc c) (sum_map_le ih))
termination_by b => sizeOf b
decreasing_by simp_wf; omega

/-! ## よく構造化されたブロック

よく構造化されていることは、ルールではなく程度の問題で、外れても理由は要らない。その程度は、読む費用の差として表れる。 -/

/-- よく構造化されている。読ませるかが文章の形から読み取れ、読ませないブロックでは、見出しが一段下を要約している。
ルールは少ないほうがよいので、この二つだけにする。 -/
def WellStructured (b : Block H C) : Prop :=
  b.intent.isSome ∧ (b.intent = some .skip → b.Summarizes)

/-- `Everywhere P b` は「ブロック `b` と、その下のどのブロックも、`P` を満たす」。 -/
inductive Everywhere (P : Block H C → Prop) : Block H C → Prop where
  | intro (b : Block H C) : P b → (∀ c ∈ b.children, Everywhere P c) → Everywhere P b

/-- 中身を読ませるブロックは、よく構造化されている。読ませるかが読み取れ、読ませないブロックでないので、要約は問われない。 -/
theorem wellStructured_of_read {b : Block H C} (h : b.intent = some .read) : b.WellStructured :=
  ⟨by simp [h], fun hs => by rw [h] at hs; cases hs⟩

/-- `P` を満たすどのブロックも `Q` を満たすなら、どこでも `P` を満たすブロックの木は、どこでも `Q` を満たす。 -/
theorem Everywhere.imp {P Q : Block H C → Prop} (hpq : ∀ b, P b → Q b) {b : Block H C} (h : Everywhere P b) :
    Everywhere Q b := by
  induction h with
  | intro b hb _ ih => exact .intro b (hpq b hb) ih

/-- よく構造化された読ませないブロックは、見出しで止まれる。 -/
theorem WellStructured.stops {b : Block H C} (hw : b.WellStructured) (hs : b.intent = some .skip) : b.Stops :=
  ⟨hs, hw.2 hs⟩

/-- よく構造化された読ませないブロックを読む費用は、見出しを読む費用に等しい。 -/
theorem cost_of_wellStructured (hc : H → Nat) (cc : C → Nat) {b : Block H C} (hw : b.WellStructured)
    (hs : b.intent = some .skip) : cost hc cc b = hc b.heading :=
  cost_of_stops hc cc (hw.stops hs)

end Block

end Knowledge.InformationArchitecture
