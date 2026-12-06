import Knowledge.Discipline.Model
import Knowledge.Documentation.Block.Model

/-! # 地図

人が読むものは、ブロックの木だけではない。ディレクトリとファイルも、名前の木（地図）をなしている。
ブロックの木は読んだ分だけ見えるが、地図は何も開かずに全体が見え、どの節もパスとして範囲を指せる。
人も機械も（ツリー表示、`grep -r`、グロブ、エージェントの探索）、同じ名前で探す範囲を絞れる。
ファイルの中のブロックは、汎用の道具では範囲として指せないので、範囲として指せる最小の単位はファイルであり、地図の葉はファイルである。
地図の形はファイルの種類によらないので、ブロックの木と同じく、ここに置く。ファイルが何であるかは、使う側が決める（`F`）。 -/

namespace Knowledge.Documentation

open Knowledge.Discipline (NoWorse)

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

/-- 範囲。節が指す、その下のファイルの集まり。ファイルなら自分一つ、ディレクトリなら下の節の範囲を並べたもの。 -/
def files : Map F → List F
  | file _ f => [f]
  | dir _ ms => (ms.attach.map fun ⟨m, _⟩ => files m).flatten

/-- 節と、その下のすべての節を、上から順に並べたもの。 -/
def nodes : Map F → List (Map F)
  | file n f => [file n f]
  | dir n ms => dir n ms :: (ms.attach.map fun ⟨m, _⟩ => nodes m).flatten

/-- ディレクトリの範囲は、下の節の範囲を並べたもの。 -/
theorem files_dir (n : String) (ms : List (Map F)) : (dir n ms).files = (ms.map files).flatten := by
  rw [files]
  conv => rhs; rw [← List.attach_map_subtype_val ms, List.map_map]
  rfl

/-- 下の節の範囲は、上の節の範囲に含まれる。 -/
theorem files_subset_of_mem {m c : Map F} (hc : c ∈ m.children) : ∀ f ∈ c.files, f ∈ m.files := by
  intro f hf
  cases m with
  | file _ _ => simp [children] at hc
  | dir n ms =>
    rw [files_dir]
    exact List.mem_flatten.mpr ⟨c.files, List.mem_map.mpr ⟨c, hc, rfl⟩, hf⟩

/-! ## 探す費用

地図が効くのは、探すときである。地図を見て、探しているものがありそうな枝を選び、その一本だけを下る。兄弟は名前を見るだけで、中は探さない。
探す費用は、地図の上で名前を見て範囲を絞る費用と、絞った範囲の中を探す費用の和である。 -/

/-- 探す人。名前を見る費用と、ファイルの中を探す費用を持つ。人と機械を分けず、この二つの与え方で両方を表す
（人なら名前を読む費用、`grep -r` ならファイルを走査する費用など）。ファイルの中の費用は、ファイルの種類が決める。 -/
structure Searcher (F : Type) where
  name : String → Nat  -- 名前を見る費用
  file : F → Nat       -- ファイルの中を探す費用

/-- 範囲の中を探す費用。範囲のファイルを探す費用の和。 -/
def Searcher.rangeCost (s : Searcher F) (m : Map F) : Nat :=
  (m.files.map s.file).sum

/-- 下の節の並びを見る費用。並んだ名前を見る費用の和。 -/
def Searcher.namesCost (s : Searcher F) (ms : List (Map F)) : Nat :=
  (ms.map fun c => s.name c.name).sum

/-- 下の節の並びから、名前 `n` の節を選ぶ。 -/
def child? (ms : List (Map F)) (n : String) : Option (Map F) :=
  ms.find? (·.name == n)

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

/-- 範囲を絞る費用。根から選んだ節までの道の各段で、並んだ名前を見る費用の和。選ばなかった節の範囲の中は探さない。 -/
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
/-- 探す費用。名前の道 `p` をたどり、各段で並んだ名前を見て、選んだ節だけを下る。道が尽きたら、その範囲の中を探す。
名前を見て絞れるのは、選んだ節の名前が一段下を要約しているときだけで、絞れない段では、その段の範囲をすべて探す。
名前の道が見つからない段も、絞れない。書かれた形どおりに探す人の費用である。 -/
noncomputable def Searcher.searchCost (s : Searcher F) : Map F → List String → Nat
  | m, [] => s.rangeCost m
  | Map.file _ f, _ :: _ => s.file f
  | Map.dir d ms, n :: p =>
    s.namesCost ms +
      match h : child? ms n with
      | some c =>
        have : sizeOf c < 1 + sizeOf ms := by
          have := List.sizeOf_lt_of_mem (mem_of_child? h); omega
        if c.Summarizes then s.searchCost c p else s.rangeCost (dir d ms)
      | none => s.rangeCost (dir d ms)

/-- ディレクトリの範囲の中を探す費用は、下の節の範囲の中を探す費用の和。 -/
theorem Searcher.rangeCost_dir (s : Searcher F) (d : String) (ms : List (Map F)) :
    s.rangeCost (dir d ms) = (ms.map s.rangeCost).sum := by
  simp only [Searcher.rangeCost, files_dir]
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons, ih]
    rfl

/-- 道をたどらなければ、探す費用は、範囲全体の中を探す費用である。 -/
theorem Searcher.searchCost_nil (s : Searcher F) (m : Map F) : s.searchCost m [] = s.rangeCost m := by
  cases m <;> simp [Searcher.searchCost]

open Classical in
/-- 選んだ節の名前が一段下を要約していれば、兄弟は名前を見るだけで、選んだ節の中だけを探す。 -/
theorem Searcher.searchCost_of_summarizes (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hs : c.Summarizes) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.searchCost c p := by
  rw [Searcher.searchCost]
  split <;> simp_all

open Classical in
/-- 選んだ節の名前が一段下を要約していなければ、絞れず、その段の範囲をすべて探す。 -/
theorem Searcher.searchCost_of_not_summarizes (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hs : ¬c.Summarizes) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.rangeCost (dir d ms) := by
  rw [Searcher.searchCost]
  split <;> simp_all

/-- `Along P m p` は「節 `m` から名前の道 `p` をたどれ、たどって選んだどの節も `P` を満たす」。 -/
inductive Along (P : Map F → Prop) : Map F → List String → Prop where
  | nil (m : Map F) : Along P m []
  | cons {d n : String} {ms : List (Map F)} {c : Map F} {p : List String} :
      child? ms n = some c → P c → Along P c p → Along P (dir d ms) (n :: p)

/-- たどって選んだどの節の名前も一段下を要約していれば、探す費用は、範囲を絞る費用と、選んだ節の範囲の中を探す費用の和である。 -/
theorem Searcher.searchCost_of_along (s : Searcher F) {m t : Map F} {p : List String}
    (h : Along Summarizes m p) (ht : m.select p = some t) :
    s.searchCost m p = s.narrowCost m p + s.rangeCost t := by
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

/-! ## よく地図になっている節

名前が下を言っていないディレクトリは、探す人（人も機械も）に、範囲を絞らせない。絞れなければ、探す費用は全体を探す費用に近づく。
よく地図になっていることは、よく構造化されていること（`Block.WellStructured`）と似た形の、別の性質である。
ルールではなく程度の問題で、外れても理由は要らない。その程度は、探す費用の差として表れる。 -/

/-- よく地図になっている。名前が一段下を要約している。ルールは少ないほうがよいので、この一つだけにする。
節は中身も読ませるかも持たないので、よく構造化されていることの「読ませるかが読み取れる」に当たるものはない。 -/
def WellMapped (m : Map F) : Prop :=
  m.Summarizes

/-- `Everywhere P m` は「節 `m` と、その下のどの節も、`P` を満たす」。 -/
def Everywhere (P : Map F → Prop) (m : Map F) : Prop :=
  ∀ t ∈ m.nodes, P t

/-- たどって選んだどの節もよく地図になっていれば、探す費用は、範囲を絞る費用と、選んだ節の範囲の中を探す費用の和である。 -/
theorem Searcher.searchCost_of_wellMapped (s : Searcher F) {m t : Map F} {p : List String}
    (h : Along WellMapped m p) (ht : m.select p = some t) :
    s.searchCost m p = s.narrowCost m p + s.rangeCost t :=
  s.searchCost_of_along h ht

/-- 選んだ節がよく地図になっていなければ、絞れず、その段の範囲をすべて探す。 -/
theorem Searcher.searchCost_of_not_wellMapped (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hw : ¬c.WellMapped) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.rangeCost (dir d ms) :=
  s.searchCost_of_not_summarizes p hc hw

private theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

/-- 選んだ節の範囲の中を探す費用は、範囲全体の中を探す費用を超えない（程度）。 -/
theorem Searcher.rangeCost_le_of_select (s : Searcher F) {m t : Map F} {p : List String}
    (ht : m.select p = some t) : NoWorse s.rangeCost t m := by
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
        rw [s.rangeCost_dir]
        exact le_sum_of_mem (List.mem_map.mpr ⟨c, mem_of_child? hc, rfl⟩)
      · simp at ht

/-! ## 見落とさないこと

名前の言うことに当たるものが、すべてその範囲にあること（絞っても見落とさないこと）は、事実をどこに置くかの問題で、SSoT の側で扱う。
ここでは定めず、仮定として置く。 -/

/-- `Says n q` は「名前 `n` が、探しているもの `q` を言う」（名前を見て、`q` がその範囲にありそうだと分かる）。 -/
opaque Says {Q : Type} : String → Q → Prop

/-- 見落とさない。地図 `m` のどの節も、名前が `q` を言うなら、`q` を持つ（`has`）ファイルは、すべてその節の範囲にある。 -/
def Exhaustive {Q : Type} (has : F → Q → Prop) (q : Q) (m : Map F) : Prop :=
  ∀ t ∈ m.nodes, Says t.name q → ∀ f ∈ m.files, has f q → f ∈ t.files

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

/-- よく地図になった道で探す。見落とさない地図で、名前が `q` を言う節を、よく地図になった節だけをたどって選べば、
`q` を持つファイルはすべて選んだ範囲にあり、探す費用は、たどった道で見た名前と、その範囲の分で済む。 -/
theorem Searcher.search_of_wellMapped {Q : Type} (s : Searcher F) (has : F → Q → Prop) {q : Q}
    {m t : Map F} {p : List String} (hx : m.Exhaustive has q) (hw : Along WellMapped m p)
    (ht : m.select p = some t) (hs : Says t.name q) :
    (∀ f ∈ m.files, has f q → f ∈ t.files) ∧ s.searchCost m p = s.narrowCost m p + s.rangeCost t :=
  ⟨hx t (mem_nodes_of_select ht) hs, s.searchCost_of_wellMapped hw ht⟩

end Map

end Knowledge.Documentation
