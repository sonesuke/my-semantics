import Knowledge.Development.Artifact.Model

/-! # 構造のモデル

よく構造化されていること（ファイルの中）と、よく地図になっていること（ファイルの並び）。どちらも程度の問題で、成果物の性質として問う。 -/

namespace Knowledge.Development

open Knowledge.InformationArchitecture (Block Map)

/-! ## よく構造化されていること

よく構造化されていることは、成果物が満たすべき性質である。ただし、SSoT と違い、外れるのに理由が要るルールではなく、程度の問題である。
新しい量は作らず、その程度は読む費用の差として表れる（`Block.cost_of_wellStructured`）。誰が読むかによらず成果物を見れば決まるので、
成果物の性質として置く。 -/

/-- よく構造化されている。どのドキュメントの、どの節の木のどのブロックも、どのソースの、どの宣言の木のどのブロックも、
よく構造化されている（`Block.WellStructured`）。ドキュメントもソースも人が読むもの（ブロックの木）なので、同じ性質を問う。 -/
def Artifact.WellStructured (a : Artifact) : Prop :=
  (∀ d ∈ a.documents, ∀ s ∈ d.sections, Block.Everywhere Block.WellStructured s) ∧
    ∀ s ∈ a.sources, ∀ b ∈ s.blocks, Block.Everywhere Block.WellStructured b

/-- ドキュメントの見出しは、読ませる（道しるべ）。どのドキュメントの節の木の、どのブロックも、中身を読ませる。
見出しで要点を言い切って中身を省けるようにする書き方（読ませない）は、ソースの宣言（`theorem` の主張など）が担う。
ドキュメントの要約は、節の見出しではなく、ファイルの説明（OKF の `description`）が受け持つ。
ソースで宣言の形が読ませるかを決める（`Source.Block.Formed`）のと同じく、ドキュメントでは書式の決まりとして、読ませるかを決める。 -/
def Artifact.DocumentsGuide (a : Artifact) : Prop :=
  ∀ d ∈ a.documents, ∀ s ∈ d.sections, Block.Everywhere (fun b => b.intent = some .read) s

/-- 見出しが読ませるドキュメントは、よく構造化されている。読ませるかが書式から読み取れ、読ませないブロックがないため。 -/
theorem Artifact.documents_wellStructured {a : Artifact} (h : a.DocumentsGuide) :
    ∀ d ∈ a.documents, ∀ s ∈ d.sections, Block.Everywhere Block.WellStructured s :=
  fun d hd s hs => (h d hd s hs).imp fun _ hb => Block.wellStructured_of_read hb

/-! ## よく地図になっていること

よく地図になっていることも、成果物が満たすべき性質で、よく構造化されていることと同じく程度の問題である。外れても理由は要らず、
その程度は探す費用の差として表れる（`Map.Searcher.searchCost_of_wellMapped`）。誰が探すかによらず成果物を見れば決まるので、
成果物の性質として置く。ファイルまでは探す費用が、ファイルの中は読む費用が効き、両者はファイルでつながる。
外部の側（`Map.UsesSeen`）は、置き場所どうしの「使う」関係と、どの置き場所がフォルダの表かを要る。どちらも成果物を見れば決まる。 -/

/-- 道 `p` にある置き場所。地図の葉のうち、根からの名前の道が `p` のもの。 -/
def Artifact.placeAt (a : Artifact) (p : List String) : Option Place :=
  (a.map.leaves.find? fun x => x.1 == p).map (·.2)

open Classical in
/-- 置き場所 `l` の道。地図の葉のうち、`l` を持つものの、根からの名前の道。 -/
noncomputable def Artifact.pathOf (a : Artifact) (l : Place) : Option (List String) :=
  (a.map.leaves.find? fun x => decide (x.2 = l)).map (·.1)

/-- `a.uses l` は「置き場所 `l` が、説明に使う置き場所」。`l` が参照する道（`Artifact.refs`）を、地図で引いて求める。
参照には、Lean の import と md の `sources`（その説明の正本）が入る。正本がなければ、その説明は成り立たないため。
md のリンクは入らない。読む人を別の説明へ案内するもので、リンク先がなくても、リンクした md の説明は成り立つため。 -/
noncomputable def Artifact.uses (a : Artifact) (l : Place) : List Place :=
  match a.pathOf l with
  | some p => (a.refs p).filterMap a.placeAt
  | none => []

/-- 名前のケバブケース。大文字の前に `-` を入れ（先頭を除く）、小文字にする。フォルダ名から説明の md の名前を求めるのに使う。 -/
def Place.kebab (s : String) : String :=
  String.ofList (go s.toList true)
where
  go : List Char → Bool → List Char
    | [], _ => []
    | c :: cs, first => (if c.isUpper && !first then ['-', c.toLower] else [c.toLower]) ++ go cs false

example : Place.kebab "PullRequest" = "pull-request" := by decide
example : Place.kebab "Artifact" = "artifact" := by decide

/-- フォルダ `dir` の中のファイル `file` が、そのフォルダの表か。表は、フォルダの外に公開するために置いたもの（入口）で、
外から使ってよい（`Map.face`）。`index.md` は、OKF の仕様がトピックの入口と定めているので、表である。
Lean にはフォルダの入口の仕様がないので、フォルダの `Model.lean` と、フォルダ名をケバブケースにした説明の md
（例：`PullRequest/pull-request.md`）を表とすることは、このリポジトリで決める。 -/
def Place.face (dir file : String) : Bool :=
  file == "index.md" || file == "Model.lean" || file == Place.kebab dir ++ ".md"

example : Place.face "PullRequest" "pull-request.md" = true := by decide
example : Place.face "PullRequest" "Approver.lean" = false := by decide

/-- よく地図になっている。断面の地図のどの節も、内部の振る舞いを構成要素で説明でき（`Map.WellMapped`）、
どの置き場所も、外部の振る舞いを兄弟で説明できる（`Map.UsesSeen`）。 -/
def Artifact.WellMapped (a : Artifact) : Prop :=
  Map.Everywhere Map.WellMapped a.map ∧ a.map.UsesSeen Place.face a.uses

end Knowledge.Development
