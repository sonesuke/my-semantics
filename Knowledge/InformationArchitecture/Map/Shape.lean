

/-! # 地図の形

ディレクトリとファイルの名前の木と、節が指す区域（その下のファイル）、根からの名前の道で節を選ぶこと。 -/

namespace Knowledge.InformationArchitecture

/-- 地図。ディレクトリとファイルの名前の木。ディレクトリは下にディレクトリとファイルの並びを持ち、ファイルは葉である。
節は名前だけを持ち、中身も読ませるかも持たない。何も開かずに全体が見えるので、中身を読むかという問いがない。
ファイルの葉は、名前の指すファイル（`F`）を持つが、地図を見るときに開くわけではない。
ディレクトリの下にブロックが来るなど、地図としてあり得ない形は、この型で防ぐ。 -/
inductive Map (F : Type) where
  | file (name : String) (leaf : F)                   -- ファイル（葉）
  | dir (name : String) (children : List (Map F))     -- ディレクトリ（下の節の並び）

namespace Map

variable {F : Type}

/-- 節の名前。 -/
def name : Map F → String
  | file n _ => n
  | dir n _ => n

/-- 下の節の並び。ファイルは下を持たない。 -/
def children : Map F → List (Map F)
  | file _ _ => []
  | dir _ ms => ms

/-- 区域。節が指す、その下のファイルの集まり。ファイルなら自分一つ、ディレクトリなら下の節の区域を並べたもの。 -/
def files : Map F → List F
  | file _ f => [f]
  | dir _ ms => (ms.attach.map fun ⟨m, _⟩ => files m).flatten

/-- 節と、その下のすべての節を、上から順に並べたもの。 -/
def nodes : Map F → List (Map F)
  | file n f => [file n f]
  | dir n ms => dir n ms :: (ms.attach.map fun ⟨m, _⟩ => nodes m).flatten

/-- ディレクトリの区域は、下の節の区域を並べたもの。 -/
theorem files_dir (n : String) (ms : List (Map F)) : (dir n ms).files = (ms.map files).flatten := by
  rw [files]
  conv => rhs; rw [← List.attach_map_subtype_val ms, List.map_map]
  rfl

/-- 下の節の区域は、上の節の区域に含まれる。 -/
theorem files_subset_of_mem {m c : Map F} (hc : c ∈ m.children) : ∀ f ∈ c.files, f ∈ m.files := by
  intro f hf
  cases m with
  | file _ _ => simp [children] at hc
  | dir n ms =>
    rw [files_dir]
    exact List.mem_flatten.mpr ⟨c.files, List.mem_map.mpr ⟨c, hc, rfl⟩, hf⟩

/-- 下の節の並びから、名前 `n` の節を選ぶ。 -/
def child? (ms : List (Map F)) (n : String) : Option (Map F) :=
  ms.find? (·.name == n)

/-- 選んだ節は、下の節の並びの一つである。 -/
theorem mem_of_child? {ms : List (Map F)} {n : String} {c : Map F} (h : child? ms n = some c) : c ∈ ms :=
  List.mem_of_find?_eq_some h

/-- `m.select p` は「節 `m` から、名前の道 `p` をたどって選んだ節」。たどれなければ none。 -/
def select : Map F → List String → Option (Map F)
  | m, [] => some m
  | file _ _, _ :: _ => none
  | dir _ ms, n :: p =>
    match h : child? ms n with
    | some c =>
      have : sizeOf c < 1 + sizeOf ms := by
        have := List.sizeOf_lt_of_mem (mem_of_child? h); omega
      select c p
    | none => none

/-- 下の節の下の節は、上の節の下の節でもある。 -/
theorem mem_nodes_dir {n : String} {ms : List (Map F)} {c t : Map F} (hc : c ∈ ms) (ht : t ∈ c.nodes) :
    t ∈ (dir n ms).nodes := by
  rw [nodes]
  refine List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨c.nodes, ?_, ht⟩)
  exact List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩

/-- 節は、自分の下の節の一つである。 -/
theorem self_mem_nodes (m : Map F) : m ∈ m.nodes := by
  cases m <;> simp [nodes]

/-- 名前の道をたどって選んだ節は、地図の節の一つである。 -/
theorem mem_nodes_of_select {m t : Map F} {p : List String} (ht : m.select p = some t) : t ∈ m.nodes := by
  induction p generalizing m with
  | nil => simp [select] at ht; subst ht; exact self_mem_nodes _
  | cons n p ih =>
    cases m with
    | file _ _ => simp [select] at ht
    | dir d ms =>
      rw [select] at ht
      split at ht
      · rename_i c hc
        exact mem_nodes_dir (mem_of_child? hc) (ih ht)
      · simp at ht

end Map

end Knowledge.InformationArchitecture
