import Knowledge.InformationArchitecture.Map.Search
import Knowledge.InformationArchitecture.Map.Uses

/-! # 地図

人が読むものは、ブロックの木だけではない。ディレクトリとファイルも、名前の木（地図）をなしている。
ブロックの木は読んだ分だけ見えるが、地図は何も開かずに全体が見え、どの節もパスとして区域を指せる。
人も機械も（ツリー表示、`grep -r`、グロブ、エージェントの探索）、同じ名前で探す区域を絞れる。
ファイルの中のブロックは、汎用の道具では区域として指せないので、区域として指せる最小の単位はファイルであり、地図の葉はファイルである。
地図の形はファイルの種類によらないので、ブロックの木と同じく、情報アーキテクチャに置く。ファイルが何であるかは、使う側が決める（`F`）。
形（`Shape.lean`）・探す費用（`Search.lean`）・節の並びとしての区域（`Zone.lean`）・外部の振る舞い（`Uses.lean`）を土台に、
ここでは、よく地図になっていることと、見落とさないことを置く。 -/

namespace Knowledge.InformationArchitecture

namespace Map

variable {F : Type}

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

/-! ## 見落とさないこと

名前の言うことに当たるものが、すべてその区域にあること（絞っても見落とさないこと）は、事実をどこに置くかの問題で、SSoT の側で扱う。
ここでは定めず、仮定として置く。外部の振る舞いを兄弟で説明できること（`Map.UsesSeen`）は、事実ではなく、ファイルがどこを使うかを問う。
見落とさないことが名前で探しているものを見落とさないのに対し、こちらは節を理解するのに要るものを見落とさない。 -/

/-- `Says n q` は「名前 `n` が、探しているもの `q` を言う」（名前を見て、`q` がその区域にありそうだと分かる）。 -/
opaque Says {Q : Type} : String → Q → Prop

/-- 見落とさない。地図 `m` のどの節も、名前が `q` を言うなら、`q` を持つ（`has`）ファイルは、すべてその節の区域にある。 -/
def Exhaustive {Q : Type} (has : F → Q → Prop) (q : Q) (m : Map F) : Prop :=
  ∀ t ∈ m.nodes, Says t.name q → ∀ f ∈ m.files, has f q → f ∈ t.files

/-- よく地図になった道で探す。見落とさない地図で、名前が `q` を言う節を、よく地図になった節だけをたどって選べば、
`q` を持つファイルはすべて選んだ区域にあり、探す費用は、たどった道で見た名前と、その区域の分で済む。 -/
theorem Searcher.search_of_wellMapped {Q : Type} (s : Searcher F) (has : F → Q → Prop) {q : Q}
    {m t : Map F} {p : List String} (hx : m.Exhaustive has q) (hw : Along WellMapped m p)
    (ht : m.select p = some t) (hs : Says t.name q) :
    (∀ f ∈ m.files, has f q → f ∈ t.files) ∧ s.searchCost m p = s.narrowCost m p + s.zoneCost t :=
  ⟨hx t (mem_nodes_of_select ht) hs, s.searchCost_of_wellMapped hw ht⟩

end Map

end Knowledge.InformationArchitecture
