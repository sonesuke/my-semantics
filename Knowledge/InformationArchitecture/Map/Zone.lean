import Knowledge.InformationArchitecture.Map.Shape

/-! # 節の並びとしての区域

地図の葉と名前の道、節の並びとしての区域と、二つの地図が区域の外で一致すること。 -/

namespace Knowledge.InformationArchitecture

namespace Map

variable {F : Type}

/-! ## 節の並びとしての区域

区域は、一つの節に限らない。地図の節をいくつか並べたものも、区域として渡せる（Issue を書く人が渡す、触れてよい場所など）。
節は、根からの名前の道（パス、`Map.select`）で指す。断面が変わっても同じ節を指せるのは、名前の道だからである。
区域のファイルは、区域の節のどれかの下にあるファイルで、その中と外とで、地図のファイルが分かれる。 -/

/-- 葉（ファイル）と、根からそのファイルまでの名前の道の組を、地図の順に並べたもの。根の名前は道に含めない（`Map.select` と同じ）。 -/
def leaves : Map F → List (List String × F)
  | file _ f => [([], f)]
  | dir _ ms => (ms.attach.map fun ⟨m, _⟩ => (leaves m).map fun x => (m.name :: x.1, x.2)).flatten

/-- ディレクトリの葉は、下の節の葉に、その節の名前を道の先頭に足して並べたもの。 -/
theorem leaves_dir (n : String) (ms : List (Map F)) :
    (dir n ms).leaves = (ms.map fun m => m.leaves.map fun x => (m.name :: x.1, x.2)).flatten := by
  rw [leaves]
  conv => rhs; rw [← List.attach_map_subtype_val ms, List.map_map]
  rfl

/-- 葉のファイルを並べると、節の区域になる。 -/
theorem leaves_map_snd : ∀ m : Map F, m.leaves.map Prod.snd = m.files
  | file _ _ => by simp [leaves, files]
  | dir n ms => by
    rw [leaves_dir, files_dir, List.map_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c hc
    have := List.sizeOf_lt_of_mem hc
    have ih := leaves_map_snd c
    simp only [Function.comp_def, List.map_map] at ih ⊢
    exact ih
termination_by m => sizeOf m
decreasing_by simp_wf; omega

/-- 名前の道 `p` をたどって選んだ節の葉は、道の前に `p` を足すと、地図の葉である。 -/
theorem mem_leaves_of_select {m t : Map F} {p : List String} (ht : m.select p = some t) :
    ∀ x ∈ t.leaves, (p ++ x.1, x.2) ∈ m.leaves := by
  induction p generalizing m with
  | nil => simp [select] at ht; subst ht; simp
  | cons n p ih =>
    cases m with
    | file _ _ => simp [select] at ht
    | dir d ms =>
      rw [select] at ht
      split at ht
      · rename_i c hc
        intro x hx
        have hn : c.name = n := by
          have := List.find?_some hc; simpa using this
        rw [leaves_dir]
        refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, mem_of_child? hc, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨(p ++ x.1, x.2), ih ht x hx, by simp [hn]⟩
      · simp at ht

/-- 節の並びとしての区域。地図の節の並びで、節は根からの名前の道で指す。 -/
structure Zone where
  paths : List (List String)  -- 区域の節（根からの名前の道）

/-- 区域が、名前の道 `p` を含む。区域の節のどれかの道が `p` の始まりである（`p` はその節の下にある）。 -/
def Zone.Contains (z : Zone) (p : List String) : Prop :=
  ∃ q ∈ z.paths, q <+: p

open Classical in
/-- 区域の中の葉。地図の葉のうち、道が区域に含まれるもの。 -/
noncomputable def Zone.inside (z : Zone) (m : Map F) : List (List String × F) :=
  m.leaves.filter fun x => decide (z.Contains x.1)

open Classical in
/-- 区域の外の葉。地図の葉のうち、道が区域に含まれないもの。 -/
noncomputable def Zone.outside (z : Zone) (m : Map F) : List (List String × F) :=
  m.leaves.filter fun x => decide (¬z.Contains x.1)

/-- 区域の外のファイル。区域の節のどれの下にもないファイルを、地図の順に並べたもの。 -/
noncomputable def Zone.outsideFiles (z : Zone) (m : Map F) : List F :=
  (z.outside m).map Prod.snd

/-- 区域のファイル。区域の節のどれかの下にあるファイルを、地図の順に並べたもの。 -/
noncomputable def Zone.files (z : Zone) (m : Map F) : List F :=
  (z.inside m).map Prod.snd

/-- 区域の節が指すファイル（その節の区域、`Map.files`）は、どれも区域のファイルである。 -/
theorem Zone.mem_files_of_select {z : Zone} {m t : Map F} {p : List String} (hp : p ∈ z.paths)
    (ht : m.select p = some t) : ∀ f ∈ t.files, f ∈ z.files m := by
  intro f hf
  rw [← leaves_map_snd] at hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
  simp only [Zone.files, Zone.inside, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨(p ++ x.1, x.2), ⟨mem_leaves_of_select ht x hx, p, hp, List.prefix_append _ _⟩, rfl⟩

/-- 地図全体を指す区域（根の節一つ）。 -/
def Zone.whole : Zone := ⟨[[]]⟩

/-- 地図全体を指す区域は、どの道も含む。 -/
theorem Zone.whole_contains (p : List String) : Zone.whole.Contains p :=
  ⟨[], by simp [Zone.whole], List.nil_prefix⟩

/-- 地図全体を指す区域のファイルは、地図のすべてのファイルである。 -/
theorem Zone.files_whole (m : Map F) : Zone.whole.files m = m.files := by
  simp only [Zone.files, Zone.inside, Zone.whole_contains, decide_true]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), leaves_map_snd]

/-- 区域の外で一致する。二つの地図の、区域の外の葉が、同じ道に同じファイルとして、同じ順に並ぶ。 -/
def Zone.SameOutside (z : Zone) (m m' : Map F) : Prop :=
  z.outside m = z.outside m'

/-- 地図全体を指す区域の外は空なので、どの二つの地図も区域の外で一致する。 -/
theorem Zone.sameOutside_whole (m m' : Map F) : Zone.whole.SameOutside m m' := by
  simp only [Zone.SameOutside, Zone.outside, Zone.whole_contains, not_true_eq_false, decide_false]
  rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp), List.filter_eq_nil_iff.mpr (fun _ _ => by simp)]

/-- 区域 `z` が区域 `z'` に含まれる。`z` が含む道は、どれも `z'` も含む。 -/
def Zone.Sub (z z' : Zone) : Prop :=
  ∀ p, z.Contains p → z'.Contains p

open Classical in
/-- 区域 `z` が区域 `z'` に含まれるなら、`z` の外で一致する二つの地図は、`z'` の外でも一致する。
`z'` の外は、`z` の外のうち、さらに `z'` の外にあるものだから。 -/
theorem Zone.SameOutside.mono {z z' : Zone} (hs : z.Sub z') {m m' : Map F} (h : z.SameOutside m m') :
    z'.SameOutside m m' := by
  have key : ∀ n : Map F, z'.outside n = (z.outside n).filter fun x => decide (¬z'.Contains x.1) := by
    intro n
    simp only [Zone.outside, List.filter_filter]
    congr 1
    funext x
    by_cases h' : z'.Contains x.1
    · simp [h']
    · have : ¬z.Contains x.1 := fun hz => h' (hs _ hz)
      simp [h', this]
  simp only [Zone.SameOutside] at h ⊢
  rw [key m, key m', h]

/-- 区域が重なる。二つの区域が、ともに含む名前の道がある。二つの作業がどちらもその道の下のファイルに触れてよいので、
並行して進めると、同じファイルを書き換えて衝突しうる。 -/
def Zone.Overlaps (z z' : Zone) : Prop :=
  ∃ p, z.Contains p ∧ z'.Contains p

/-- 区域が重なることは、対称である。 -/
theorem Zone.Overlaps.symm {z z' : Zone} (h : z.Overlaps z') : z'.Overlaps z :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h2, h1⟩

/-- 区域の外で一致することは、同値関係である。 -/
theorem Zone.SameOutside.refl (z : Zone) (m : Map F) : z.SameOutside m m := rfl

theorem Zone.SameOutside.symm {z : Zone} {m m' : Map F} (h : z.SameOutside m m') : z.SameOutside m' m :=
  Eq.symm h

theorem Zone.SameOutside.trans {z : Zone} {m₁ m₂ m₃ : Map F} (h₁ : z.SameOutside m₁ m₂)
    (h₂ : z.SameOutside m₂ m₃) : z.SameOutside m₁ m₃ :=
  Eq.trans h₁ h₂

end Map

end Knowledge.InformationArchitecture
