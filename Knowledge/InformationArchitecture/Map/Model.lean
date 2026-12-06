import Knowledge.Discipline.Model
import Knowledge.InformationArchitecture.Block.Model

/-! # 地図

人が読むものは、ブロックの木だけではない。ディレクトリとファイルも、名前の木（地図）をなしている。
ブロックの木は読んだ分だけ見えるが、地図は何も開かずに全体が見え、どの節もパスとして区域を指せる。
人も機械も（ツリー表示、`grep -r`、グロブ、エージェントの探索）、同じ名前で探す区域を絞れる。
ファイルの中のブロックは、汎用の道具では区域として指せないので、区域として指せる最小の単位はファイルであり、地図の葉はファイルである。
地図の形はファイルの種類によらないので、ブロックの木と同じく、情報アーキテクチャに置く。ファイルが何であるかは、使う側が決める（`F`）。 -/

namespace Knowledge.InformationArchitecture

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

/-! ## よく地図になっている節

名前が下を言っていないディレクトリは、探す人（人も機械も）に、区域を絞らせない。絞れなければ、探す費用は全体を探す費用に近づく。
よく地図になっていることには、内部の側（名前が一段下を要約している）と、外部の側（兄弟で説明できる、`Map.UsesSeen`）がある。
よく地図になっていることは、よく構造化されていること（`Block.WellStructured`）と似た形の、別の性質である。
ルールではなく程度の問題で、外れても理由は要らない。その程度は、探す費用の差として表れる。 -/

/-- よく地図になっている（内部の側）。名前が一段下を要約している。節の内部の振る舞いは、構成要素（一段下）で説明できる。
外部の振る舞いを兄弟で説明できること（`Map.UsesSeen`）は、節どうしの「使う」関係を要るので、地図全体の性質として別に置く。
ルールは少ないほうがよいので、この二つだけにする。
節は中身も読ませるかも持たないので、よく構造化されていることの「読ませるかが読み取れる」に当たるものはない。 -/
def WellMapped (m : Map F) : Prop :=
  m.Summarizes

/-- `Everywhere P m` は「節 `m` と、その下のどの節も、`P` を満たす」。 -/
def Everywhere (P : Map F → Prop) (m : Map F) : Prop :=
  ∀ t ∈ m.nodes, P t

/-- たどって選んだどの節もよく地図になっていれば、探す費用は、区域を絞る費用と、選んだ節の区域の中を探す費用の和である。 -/
theorem Searcher.searchCost_of_wellMapped (s : Searcher F) {m t : Map F} {p : List String}
    (h : Along WellMapped m p) (ht : m.select p = some t) :
    s.searchCost m p = s.narrowCost m p + s.zoneCost t :=
  s.searchCost_of_along h ht

/-- 選んだ節がよく地図になっていなければ、絞れず、その段の区域をすべて探す。 -/
theorem Searcher.searchCost_of_not_wellMapped (s : Searcher F) {d n : String} {ms : List (Map F)} {c : Map F}
    (p : List String) (hc : child? ms n = some c) (hw : ¬c.WellMapped) :
    s.searchCost (dir d ms) (n :: p) = s.namesCost ms + s.zoneCost (dir d ms) :=
  s.searchCost_of_not_summarizes p hc hw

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

/-! ## 見落とさないこと

名前の言うことに当たるものが、すべてその区域にあること（絞っても見落とさないこと）は、事実をどこに置くかの問題で、SSoT の側で扱う。
ここでは定めず、仮定として置く。外部の振る舞いを兄弟で説明できること（`Map.UsesSeen`）は、事実ではなく、ファイルがどこを使うかを問う。
見落とさないことが名前で探しているものを見落とさないのに対し、こちらは節を理解するのに要るものを見落とさない。 -/

/-- `Says n q` は「名前 `n` が、探しているもの `q` を言う」（名前を見て、`q` がその区域にありそうだと分かる）。 -/
opaque Says {Q : Type} : String → Q → Prop

/-- 見落とさない。地図 `m` のどの節も、名前が `q` を言うなら、`q` を持つ（`has`）ファイルは、すべてその節の区域にある。 -/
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
`q` を持つファイルはすべて選んだ区域にあり、探す費用は、たどった道で見た名前と、その区域の分で済む。 -/
theorem Searcher.search_of_wellMapped {Q : Type} (s : Searcher F) (has : F → Q → Prop) {q : Q}
    {m t : Map F} {p : List String} (hx : m.Exhaustive has q) (hw : Along WellMapped m p)
    (ht : m.select p = some t) (hs : Says t.name q) :
    (∀ f ∈ m.files, has f q → f ∈ t.files) ∧ s.searchCost m p = s.narrowCost m p + s.zoneCost t :=
  ⟨hx t (mem_nodes_of_select ht) hs, s.searchCost_of_wellMapped hw ht⟩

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

/-- 区域の外で一致することは、同値関係である。 -/
theorem Zone.SameOutside.refl (z : Zone) (m : Map F) : z.SameOutside m m := rfl

theorem Zone.SameOutside.symm {z : Zone} {m m' : Map F} (h : z.SameOutside m m') : z.SameOutside m' m :=
  Eq.symm h

theorem Zone.SameOutside.trans {z : Zone} {m₁ m₂ m₃ : Map F} (h₁ : z.SameOutside m₁ m₂)
    (h₂ : z.SameOutside m₂ m₃) : z.SameOutside m₁ m₃ :=
  Eq.trans h₁ h₂

/-! ## 外部の振る舞い

節の内部の振る舞いは、構成要素（一段下）で説明できる。名前が一段下を要約していること（`Map.Summarizes`）は、こちらを問う。
節の外部の振る舞いは、兄弟（祖先の兄弟を含む）で説明できる。兄弟について使ってよいのは、その節の表までで、兄弟の内部には手を入れない。
兄弟は、根からその節まで下りる途中で、各段に見る節である。区域を絞るときに名前を見る節と同じなので、外部の振る舞いを説明するのに
要るものは、区域を絞る途中で、もう名前を見ている。横断的なものを、使う側がみな兄弟になる段まで持ち上げることも、ここから導ける。 -/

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
      simp [Searcher.namesCost, List.map_append, List.sum_append]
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
表と定めるファイルは、言語やフォーマットの仕様が入口と定めるもの（OKF の `index.md` など）と、仕様が定めないところで使う側が決めるもの（このリポジトリでは、フォルダの `Model.lean` と説明の md）からなる。
ディレクトリの表をすぐ下のファイルに限るのは、表が下の節の内部を見せないようにするため。 -/
def face (fc : F → Bool) : Map F → List F
  | file _ f => [f]
  | dir _ ms => ms.filterMap fun
    | file _ f => if fc f then some f else none
    | dir _ _ => none

/-- 節の表は、その節の区域のファイルである。 -/
theorem mem_files_of_mem_face {fc : F → Bool} {m : Map F} {f : F} (hf : f ∈ m.face fc) : f ∈ m.files := by
  cases m with
  | file _ _ => simpa [face, files] using hf
  | dir n ms =>
    simp only [face, List.mem_filterMap] at hf
    obtain ⟨c, hc, hcf⟩ := hf
    cases c with
    | file _ g =>
      have : g = f := by by_cases h : fc g <;> simp_all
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
def seenFaces (fc : F → Bool) (m : Map F) (p : List String) : List F :=
  (m.seen p).flatMap (face fc)

/-- 外部の振る舞いを兄弟で説明できる。どのファイルも、使う先（`uses`）は、根からそのファイルまで下りる途中で各段に見た節の表である。
自分の区域の中の節も途中で見るので、自分の区域の中を使うことも、ここに入る。ただし、区域の中でも、各段の兄弟の内部には手を入れない。
ルールは少ないほうがよいので、内部の側（`Map.WellMapped`）と合わせて二つだけにする。 -/
def UsesSeen (fc : F → Bool) (uses : F → List F) (m : Map F) : Prop :=
  ∀ x ∈ m.leaves, ∀ g ∈ uses x.2, g ∈ m.seenFaces fc x.1

/-- 外部の振る舞いを兄弟で説明できる地図で、名前の道 `p` で選んだ節 `t` の区域のファイルが使う先は、
`t` の区域の中か、`p` の途中で各段に見た節の表である。節を理解するのに要るものは、根からその節まで下りる途中で
各段に見た兄弟と、その節の区域の中にすべてある。 -/
theorem UsesSeen.mem_of_select {fc : F → Bool} {uses : F → List F} {m t : Map F} {p : List String}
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
noncomputable def Searcher.findCost (s : Searcher F) (fc : F → Bool) (m t : Map F) (p : List String) (g : F) : Nat :=
  if g ∈ t.files then 0 else if g ∈ m.seenFaces fc p then s.file g else s.zoneCost m

/-- 節を理解する費用。区域を絞り、選んだ節 `t` の区域の中を探し、区域のファイルが使う先を見つける。 -/
noncomputable def Searcher.understandCost (s : Searcher F) (fc : F → Bool) (uses : F → List F) (m t : Map F)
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
theorem Searcher.understandCost_of_usesSeen (s : Searcher F) {fc : F → Bool} {uses : F → List F} {m t : Map F}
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
theorem Searcher.findCost_of_not_seen (s : Searcher F) {fc : F → Bool} {m t : Map F} {p : List String} {g : F}
    (hin : g ∉ t.files) (hface : g ∉ m.seenFaces fc p) : s.findCost fc m t p g = s.zoneCost m := by
  simp [Searcher.findCost, hin, hface]

end Map

end Knowledge.InformationArchitecture
