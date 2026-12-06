import Knowledge.InformationArchitecture.Map.Search
import Knowledge.InformationArchitecture.Map.Zone

/-! # 外部の振る舞い

節の外部の振る舞いを兄弟で説明できること。各段に見る節、節の表、使う先を見つける費用と節を理解する費用。 -/

namespace Knowledge.InformationArchitecture

namespace Map

variable {F : Type}

/-! ## 外部の振る舞い

節の内部の振る舞いは、構成要素（一段下）で説明できる。名前が一段下を要約していること（`Map.Summarizes`）は、こちらを問う。
節の外部の振る舞いは、兄弟（祖先の兄弟を含む）で説明できる。兄弟について使ってよいのは、その節の表までで、兄弟の内部には手を入れない。
兄弟は、根からその節まで下りる途中で、各段に見る節である。区域を絞るときに名前を見る節と同じなので、外部の振る舞いを説明するのに
要るものは、区域を絞る途中で、もう名前を見ている。二つのファイルが同じものを使うなら、それは両方のファイルから下りる途中で見た節の表にある（`Map.UsesSeen.mem_seenFaces_of_shared`）。
横断的なものを、使う側がみな兄弟になる段まで持ち上げることになるのは、このためである。 -/

/-- 名前の道 `p` をたどる途中で、各段に見る節。各段の下の節の並び（選んだ節と、その兄弟）を、上から順に並べる。
道がたどれなくなった段より下は見ない。 -/
def seen : Map F → List String → List (Map F)
  | dir _ ms, n :: p =>
    ms ++
      match h : child? ms n with
      | some c =>
        have : sizeOf c < 1 + sizeOf ms := by
          have := List.sizeOf_lt_of_mem (mem_of_child? h); omega
        seen c p
      | none => []
  | _, _ => []

/-- 区域を絞る費用は、各段に見る節の名前を見る費用の和である。外部の振る舞いを説明する兄弟の名前は、区域を絞る途中で、もう見ている。 -/
theorem Searcher.narrowCost_eq_namesCost_seen (s : Searcher F) :
    ∀ (m : Map F) (p : List String), s.narrowCost m p = s.namesCost (m.seen p)
  | Map.file _ _, [] => by simp [Searcher.narrowCost, seen, Searcher.namesCost]
  | Map.dir _ _, [] => by simp [Searcher.narrowCost, seen, Searcher.namesCost]
  | Map.file _ _, _ :: _ => by simp [Searcher.narrowCost, seen, Searcher.namesCost]
  | Map.dir d ms, n :: p => by
    rw [Searcher.narrowCost, seen]
    split
    · rename_i c hc
      have := List.sizeOf_lt_of_mem (mem_of_child? hc)
      rw [s.narrowCost_eq_namesCost_seen c p]
      split
      · rename_i c' hc'
        rw [hc] at hc'; cases hc'
        simp [Searcher.namesCost, List.map_append, List.sum_append]
      · rename_i hn; rw [hc] at hn; cases hn
    · rename_i hn
      split
      · rename_i c' hc'; rw [hn] at hc'; cases hc'
      · simp [Searcher.namesCost]
termination_by m => sizeOf m
decreasing_by simp_wf; omega

/-- 名前の道 `p` で選んだ節 `t` から、さらに道 `y` をたどるとき、各段に見る節は、`p` の途中で見る節と、`t` から `y` の途中で見る節である。 -/
theorem seen_append {m t : Map F} {p : List String} (ht : m.select p = some t) (y : List String) :
    m.seen (p ++ y) = m.seen p ++ t.seen y := by
  induction p generalizing m with
  | nil => simp [select] at ht; subst ht; cases m <;> simp [seen]
  | cons n p ih =>
    cases m with
    | file _ _ => simp [select] at ht
    | dir d ms =>
      rw [select] at ht
      split at ht
      · rename_i c hc
        have hct : c.select p = some t := ht
        simp only [List.cons_append, seen]
        split
        · rename_i c' hc'
          rw [hc] at hc'; cases hc'
          rw [ih hct, List.append_assoc]
        · rename_i hn; rw [hc] at hn; cases hn
      · simp at ht

/-- 節の表。節の外に公開するために置いたもの（入口）で、節の外から使ってよいファイル。ファイルなら自分一つ。ディレクトリなら、すぐ下のファイルのうち、表と定めたもの（`fc`）。
表かは、ファイルの中身ではなく、フォルダの名前とファイルの名前で決める（`fc 区域の名前 ファイルの名前`）。入口は、中身を開かずに名前で見つけるものだからである。
表と定めるファイルは、言語やフォーマットの仕様が入口と定めるもの（OKF の `index.md` など）と、仕様が定めないところで使う側が決めるもの（このリポジトリでは、フォルダの `Model.lean` と説明の md）からなる。
ディレクトリの表をすぐ下のファイルに限るのは、表が下の節の内部を見せないようにするため。 -/
def face (fc : String → String → Bool) : Map F → List F
  | file _ f => [f]
  | dir n ms => ms.filterMap fun
    | file m f => if fc n m then some f else none
    | dir _ _ => none

/-- 節の表は、その節の区域のファイルである。 -/
theorem mem_files_of_mem_face {fc : String → String → Bool} {m : Map F} {f : F} (hf : f ∈ m.face fc) : f ∈ m.files := by
  cases m with
  | file _ _ => simpa [face, files] using hf
  | dir n ms =>
    simp only [face, List.mem_filterMap] at hf
    obtain ⟨c, hc, hcf⟩ := hf
    cases c with
    | file _ g =>
      have : g = f := by split at hcf <;> simp_all
      subst this
      exact files_subset_of_mem (m := dir n ms) (c := file _ g) hc g (by simp [files])
    | dir _ _ => simp at hcf

/-- 名前の道をたどる途中で各段に見る節の区域は、もとの節の区域に含まれる。 -/
theorem files_subset_of_mem_seen {t c : Map F} {y : List String} (hc : c ∈ t.seen y) :
    ∀ f ∈ c.files, f ∈ t.files := by
  induction y generalizing t with
  | nil => cases t <;> simp [seen] at hc
  | cons n y ih =>
    cases t with
    | file _ _ => simp [seen] at hc
    | dir d ms =>
      simp only [seen] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact files_subset_of_mem (m := dir d ms) hc
      · split at hc
        · rename_i c' hc'
          intro f hf
          exact files_subset_of_mem (m := dir d ms) (mem_of_child? hc') f (ih hc f hf)
        · simp at hc

/-- 名前の道 `p` の途中で各段に見る節の表を、上から順に並べたもの。 -/
def seenFaces (fc : String → String → Bool) (m : Map F) (p : List String) : List F :=
  (m.seen p).flatMap (face fc)

/-- 外部の振る舞いを兄弟で説明できる。どのファイルも、使う先（`uses`）は、根からそのファイルまで下りる途中で各段に見た節の表である。
自分の区域の中の節も途中で見るので、自分の区域の中を使うことも、ここに入る。ただし、区域の中でも、各段の兄弟の内部には手を入れない。
ルールは少ないほうがよいので、内部の側（`Map.WellMapped`）と合わせて二つだけにする。 -/
def UsesSeen (fc : String → String → Bool) (uses : F → List F) (m : Map F) : Prop :=
  ∀ x ∈ m.leaves, ∀ g ∈ uses x.2, g ∈ m.seenFaces fc x.1

/-- 外部の振る舞いを兄弟で説明できる地図で、二つのファイル `x`・`y` が同じもの `g` を使うなら、`g` は、両方のファイルから
下りる途中で見た節の表にある。使う側の一つの中に置けば、ほかの使う側からは見えないので、使う側がみな兄弟になる段まで持ち上げることになる。 -/
theorem UsesSeen.mem_seenFaces_of_shared {fc : String → String → Bool} {uses : F → List F} {m : Map F} (h : m.UsesSeen fc uses)
    {x y : List String × F} (hx : x ∈ m.leaves) (hy : y ∈ m.leaves) {g : F} (hgx : g ∈ uses x.2) (hgy : g ∈ uses y.2) :
    g ∈ m.seenFaces fc x.1 ∧ g ∈ m.seenFaces fc y.1 :=
  ⟨h x hx g hgx, h y hy g hgy⟩

/-- 外部の振る舞いを兄弟で説明できる地図で、名前の道 `p` で選んだ節 `t` の区域のファイルが使う先は、
`t` の区域の中か、`p` の途中で各段に見た節の表である。節を理解するのに要るものは、根からその節まで下りる途中で
各段に見た兄弟と、その節の区域の中にすべてある。 -/
theorem UsesSeen.mem_of_select {fc : String → String → Bool} {uses : F → List F} {m t : Map F} {p : List String}
    (h : m.UsesSeen fc uses) (ht : m.select p = some t) :
    ∀ f ∈ t.files, ∀ g ∈ uses f, g ∈ t.files ∨ g ∈ m.seenFaces fc p := by
  intro f hf g hg
  rw [← leaves_map_snd] at hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
  have := h _ (mem_leaves_of_select ht x hx) g hg
  simp only [seenFaces, seen_append ht, List.flatMap_append, List.mem_append] at this
  rcases this with hp | hy
  · exact Or.inr hp
  · obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.mp hy
    exact Or.inl (files_subset_of_mem_seen hc g (mem_files_of_mem_face hgc))

open Classical in
/-- 使う先を見つける費用。選んだ節 `t` の区域の中なら、もう探しているので要らない。各段に見た節の表なら、名前をもう見ているので、
そのファイルの中を探すだけで済む。どちらでもなければ、名前で絞れず、地図全体を探す。 -/
noncomputable def Searcher.findCost (s : Searcher F) (fc : String → String → Bool) (m t : Map F) (p : List String) (g : F) : Nat :=
  if g ∈ t.files then 0 else if g ∈ m.seenFaces fc p then s.file g else s.zoneCost m

/-- 節を理解する費用。区域を絞り、選んだ節 `t` の区域の中を探し、区域のファイルが使う先を見つける。 -/
noncomputable def Searcher.understandCost (s : Searcher F) (fc : String → String → Bool) (uses : F → List F) (m t : Map F)
    (p : List String) : Nat :=
  s.narrowCost m p + s.zoneCost t + ((t.files.flatMap uses).map (s.findCost fc m t p)).sum

private theorem sum_map_le {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- 外部の振る舞いを兄弟で説明できる地図では、節を理解する費用は、区域を絞る費用と、選んだ節の区域の中を探す費用と、
使う先のファイルの中を探す費用の和を超えない。使う先を探すのに、名前をさらに見ることも、地図全体を探すこともない。 -/
theorem Searcher.understandCost_of_usesSeen (s : Searcher F) {fc : String → String → Bool} {uses : F → List F} {m t : Map F}
    {p : List String} (h : m.UsesSeen fc uses) (ht : m.select p = some t) :
    s.understandCost fc uses m t p ≤ s.narrowCost m p + s.zoneCost t + ((t.files.flatMap uses).map s.file).sum := by
  apply Nat.add_le_add_left
  apply sum_map_le
  intro g hg
  obtain ⟨f, hf, hgf⟩ := List.mem_flatMap.mp hg
  unfold Searcher.findCost
  rcases h.mem_of_select ht f hf g hgf with hin | hface
  · simp [hin]
  · by_cases hin : g ∈ t.files
    · simp [hin]
    · simp [hin, hface]

open Classical in
/-- 使う先が、選んだ節の区域の外にあり、各段に見た節の表でもなければ（外部の振る舞いを兄弟で説明できなければ）、
名前で絞れず、地図全体を探す。 -/
theorem Searcher.findCost_of_not_seen (s : Searcher F) {fc : String → String → Bool} {m t : Map F} {p : List String} {g : F}
    (hin : g ∉ t.files) (hface : g ∉ m.seenFaces fc p) : s.findCost fc m t p g = s.zoneCost m := by
  simp [Searcher.findCost, hin, hface]

end Map

end Knowledge.InformationArchitecture
