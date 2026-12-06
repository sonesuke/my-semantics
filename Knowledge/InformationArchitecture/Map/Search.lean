import Knowledge.Discipline.Model
import Knowledge.InformationArchitecture.Block.Model
import Knowledge.InformationArchitecture.Map.Shape

/-! # 探す費用

名前を見て区域を絞る費用と、絞った区域の中を探す費用。名前が一段下を要約しているときだけ、絞れる。 -/

namespace Knowledge.InformationArchitecture

open Knowledge.Discipline (NoWorse)

namespace Map

variable {F : Type}

/-! ## 探す費用

地図が効くのは、探すときである。地図を見て、探しているものがありそうな枝を選び、その一本だけを下る。兄弟は名前を見るだけで、中は探さない。
探す費用は、地図の上で名前を見て区域を絞る費用と、絞った区域の中を探す費用の和である。 -/

/-- 探す人。名前を見る費用と、ファイルの中を探す費用を持つ。人と機械を分けず、この二つの与え方で両方を表す
（人なら名前を読む費用、`grep -r` ならファイルを走査する費用など）。ファイルの中の費用は、ファイルの種類が決める。 -/
structure Searcher (F : Type) where
  name : String → Nat  -- 名前を見る費用
  file : F → Nat       -- ファイルの中を探す費用

/-- 区域の中を探す費用。区域のファイルを探す費用の和。 -/
def Searcher.zoneCost (s : Searcher F) (m : Map F) : Nat :=
  (m.files.map s.file).sum

/-- 下の節の並びを見る費用。並んだ名前を見る費用の和。 -/
def Searcher.namesCost (s : Searcher F) (ms : List (Map F)) : Nat :=
  (ms.map fun c => s.name c.name).sum

/-- 区域を絞る費用。根から選んだ節までの道の各段で、並んだ名前を見る費用の和。選ばなかった節の区域の中は探さない。 -/
def Searcher.narrowCost (s : Searcher F) : Map F → List String → Nat
  | dir _ ms, n :: p =>
    s.namesCost ms +
      match h : child? ms n with
      | some c =>
        have : sizeOf c < 1 + sizeOf ms := by
          have := List.sizeOf_lt_of_mem (mem_of_child? h); omega
        s.narrowCost c p
      | none => 0
  | _, _ => 0

/-- 名前が一段下を要約している。ディレクトリなら名前が下の節の名前を、ファイルなら名前がファイルを、短く言っている（`Block.Condenses`）。
ブロックの見出しの要約（`Block.Summarizes`）と同じく、一段下だけを相手にし、読む人によらない。 -/
def Summarizes : Map F → Prop
  | file n f => Block.Condenses n f
  | dir n ms => Block.Condenses n (ms.map name)

open Classical in
/-- 探す費用。名前の道 `p` をたどり、各段で並んだ名前を見て、選んだ節だけを下る。道が尽きたら、その区域の中を探す。
名前を見て絞れるのは、選んだ節の名前が一段下を要約しているときだけで、絞れない段では、その段の区域をすべて探す。
名前の道が見つからない段も、絞れない。書かれた形どおりに探す人の費用である。 -/
noncomputable def Searcher.searchCost (s : Searcher F) : Map F → List String → Nat
  | m, [] => s.zoneCost m
  | Map.file _ f, _ :: _ => s.file f
  | Map.dir d ms, n :: p =>
    s.namesCost ms +
      match h : child? ms n with
      | some c =>
        have : sizeOf c < 1 + sizeOf ms := by
          have := List.sizeOf_lt_of_mem (mem_of_child? h); omega
        if c.Summarizes then s.searchCost c p else s.zoneCost (dir d ms)
      | none => s.zoneCost (dir d ms)

/-- ディレクトリの区域の中を探す費用は、下の節の区域の中を探す費用の和。 -/
theorem Searcher.zoneCost_dir (s : Searcher F) (d : String) (ms : List (Map F)) :
    s.zoneCost (dir d ms) = (ms.map s.zoneCost).sum := by
  simp only [Searcher.zoneCost, files_dir]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih]
    rfl

/-- 道をたどらなければ、探す費用は、区域全体の中を探す費用である。 -/
theorem Searcher.searchCost_nil (s : Searcher F) (m : Map F) : s.searchCost m [] = s.zoneCost m := by
  cases m <;> simp [Searcher.searchCost]

open Classical in
/-- 選んだ節の名前が一段下を要約していれば、兄弟は名前を見るだけで、選んだ節の中だけを探す。 -/
theorem Searcher.searchCost_of_summarizes (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hs : c.Summarizes) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.searchCost c p := by
  rw [Searcher.searchCost]
  split <;> simp_all

open Classical in
/-- 選んだ節の名前が一段下を要約していなければ、絞れず、その段の区域をすべて探す。 -/
theorem Searcher.searchCost_of_not_summarizes (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hs : ¬c.Summarizes) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.zoneCost (dir d ms) := by
  rw [Searcher.searchCost]
  split <;> simp_all

/-- `Along P m p` は「節 `m` から名前の道 `p` をたどれ、たどって選んだどの節も `P` を満たす」。 -/
inductive Along (P : Map F → Prop) : Map F → List String → Prop where
  | nil (m : Map F) : Along P m []
  | cons {d n : String} {ms : List (Map F)} {c : Map F} {p : List String} :
      child? ms n = some c → P c → Along P c p → Along P (dir d ms) (n :: p)

/-- たどって選んだどの節の名前も一段下を要約していれば、探す費用は、区域を絞る費用と、選んだ節の区域の中を探す費用の和である。 -/
theorem Searcher.searchCost_of_along (s : Searcher F) {m t : Map F} {p : List String}
    (h : Along Summarizes m p) (ht : m.select p = some t) :
    s.searchCost m p = s.narrowCost m p + s.zoneCost t := by
  induction h with
  | nil m =>
    cases m <;> simp_all [select, Searcher.searchCost_nil, Searcher.narrowCost]
  | @cons d n ms c p hc hs _ ih =>
    rw [s.searchCost_of_summarizes p hc hs]
    have hsel : c.select p = some t := by
      rw [select] at ht; split at ht <;> simp_all
    have hn : s.narrowCost (dir d ms) (n :: p) = s.namesCost ms + s.narrowCost c p := by
      rw [Searcher.narrowCost]; split <;> simp_all
    rw [ih hsel, hn, Nat.add_assoc]

/-- 並びの要素は、並びの和を超えない。 -/
private theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- 選んだ節の区域の中を探す費用は、区域全体の中を探す費用を超えない（程度）。 -/
theorem Searcher.zoneCost_le_of_select (s : Searcher F) {m t : Map F} {p : List String}
    (ht : m.select p = some t) : NoWorse s.zoneCost t m := by
  induction p generalizing m with
  | nil => simp [select] at ht; subst ht; exact Nat.le_refl _
  | cons n p ih =>
    cases m with
    | file _ _ => simp [select] at ht
    | dir d ms =>
      rw [select] at ht
      split at ht
      · rename_i c hc
        refine Nat.le_trans (ih ht) ?_
        rw [s.zoneCost_dir]
        exact le_sum_of_mem (List.mem_map.mpr ⟨c, mem_of_child? hc, rfl⟩)
      · simp at ht

end Map

end Knowledge.InformationArchitecture
