import Knowledge.Discipline.Model
import Knowledge.Development.Requirement.Model
import Knowledge.Development.Need.Model
import Knowledge.Development.Behavior.Model
import Knowledge.Development.Constraint.Model
import Knowledge.Documentation.Model
import Knowledge.InformationArchitecture.Model
import Knowledge.DomainModeling.Model

/-! # 成果物のモデル

成果物は、リポジトリの断面（ある時点のブランチの中身）として扱う。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits Accepts)

open Knowledge.Documentation (Document)
open Knowledge.InformationArchitecture (Block Map)

/-- 実装。コード。振る舞いを実現するのは、コードだけである。 -/
opaque Implementation : Type

/-- コメント。コードに添えて書く文章。振る舞いは実現しないが、ルールに適合し、読まれる。 -/
opaque Comment : Type

/-- 宣言の形。ソースは Lean に限らないので、言語のキーワードではなく、言語によらない分類で定める。
どの言語のキーワードがどの形に当たるかは、言語が決める（Lean での例を構成子ごとに書く）。 -/
inductive Source.Form where
  | claim        -- 主張：主張と、その証明（Lean の `theorem`）
  | definition   -- 定義：名前と、その定義の式（Lean の `def`・`abbrev`）
  | declaration  -- 中身のない宣言：名前と型だけで、本文を持たない（Lean の `opaque`）
  | witness      -- 実現と例：型の性質の実現や、使い方の例（Lean の `instance`・`example`）
  | type         -- 型の宣言：フィールドや構成子（Lean の `structure`・`inductive`）
  deriving DecidableEq

/-- 宣言の形が表す、読ませるか。ソースでは、宣言の形が、中身を読ませるかを表す。
主張は、主張が証明の要約なので読ませない。定義は、docstring が意味を要約し、本文はその形式化なので読ませない。
中身のない宣言は読む本文がなく、実現と例は名前と型で足りるので、読ませない。
型の宣言は、フィールドや構成子そのものが中身で、読まないと何を持つかが分からないので、読ませる。 -/
def Source.Form.intent : Source.Form → Option InformationArchitecture.Block.Intent
  | .claim | .definition | .declaration | .witness => some .skip
  | .type => some .read

/-- どの形も、読ませるかが決まっている。 -/
theorem Source.Form.intent_isSome (f : Source.Form) : f.intent.isSome := by
  cases f <;> rfl

/-- ソースのブロックの見出し。名前と型と docstring。名前と型はコードでもあり、機械も読む。
docstring は中身の要約が役目なので、コードの言っていることを言い直してよく、そうあり続ける理由も持つ。 -/
structure Source.Heading where
  form : Source.Form             -- 宣言の形（主張・定義など）
  signature : Implementation     -- 名前と型
  docstring : Option Comment

/-- ソースのブロックの中身。本文のコードと、本文の中のコメント。本文の中のコメントは、中身を読む人のためのもの。 -/
structure Source.Body where
  code : Implementation          -- 本文のコード
  comments : List Comment        -- 本文の中のコメント（`--`）

/-- 見出しで使っている語。名前と型と docstring から読み取る。 -/
opaque Source.Heading.words : Source.Heading → List Documentation.Word

/-- 中身で使っている語。本文のコードと、本文の中のコメントから読み取る。 -/
opaque Source.Body.words : Source.Body → List Documentation.Word

/-- ソースのブロック。見出しが名前と型と docstring で、中身が本文のコードと本文の中のコメント。 -/
abbrev Source.Block : Type := InformationArchitecture.Block Source.Heading Source.Body

/-- 宣言の形どおりに、読ませるかを持つ。 -/
def Source.Block.Formed (b : Source.Block) : Prop :=
  b.intent = b.heading.form.intent

/-- 形どおりのブロックは、読ませるかが読み取れる（よく構造化されていることの一つめ）。
読ませないブロックでは、見出し（名前と型と docstring）が本文を要約しているか（二つめ）が、なお問われる。 -/
theorem Source.Block.intent_isSome_of_formed {b : Source.Block} (h : b.Formed) : b.intent.isSome := by
  rw [h]; exact b.heading.form.intent_isSome

/-- ソース。同じ一つの文章を、人と機械の両方が読むもの。人には宣言のブロックの木として、機械には実行するコードとして読まれる。
人向けの説明と機械向けのコードを別々に書けば写しになるが、一つの文章を両方に読ませることで、それを避けている。
だから、コードの本文も人が読める形で書く必要があり、ブロックの木であることがソースにもそのまま当てはまる。
どのブロックも、宣言の形どおりに読ませるかを持つ。 -/
structure Source where
  blocks : List Source.Block                                      -- 宣言のブロックの並び
  formed : ∀ b ∈ blocks, InformationArchitecture.Block.Everywhere Source.Block.Formed b   -- どのブロックも、形どおりに読ませるかを持つ

/-- ソースのすべてのブロック。上から順に並べる。 -/
def Source.allBlocks (s : Source) : List Source.Block :=
  s.blocks.flatMap InformationArchitecture.Block.flatten

/-- ソースのコード。機械が実行するもの。どのブロックの、見出しの名前と型と、本文のコード。 -/
def Source.code (s : Source) : List Implementation :=
  s.allBlocks.flatMap fun b => [b.heading.signature, b.content.code]

/-- ソースのコメント。どのブロックの、docstring と、本文の中のコメント。 -/
def Source.comments (s : Source) : List Comment :=
  s.allBlocks.flatMap fun b => b.heading.docstring.toList ++ b.content.comments

/-- 人が書く設定 -/
opaque Config : Type

/-- 画像など。人が置く、文章でもコードでもないもの。 -/
opaque Media : Type

/-- それ以外。ドキュメントでもソースでもなく、人が書き、手を加えるもの。 -/
inductive Other where
  | config (c : Config)  -- 人が書く設定
  | media (m : Media)    -- 画像など

/-! ## 観測される振る舞い

期待される振る舞い（`Behavior`）は、前提を満たす状態と引数の組ごとに期待値（意図された新たな状態）を持ち、仕様の側にある。
観測される振る舞いは、実装全体が決め、操作を動かしたときに返る新たな状態として現れる。二つを前提を満たす状態と引数の組ごとに照合して、
同じなら、実装全体が振る舞いを実現している。 -/

/-- 観測される振る舞い。実装全体 `impl` で、名前 `op` の操作を、因子 `fs` の状態 `c` と、引数の因子 `ps` の引数 `x` を渡して
動かしたときに返る新たな状態。実装全体が、操作と、状態と引数の組ごとに決める。中身は開かない（状態をそのまま返す値は、
型が空でないことを示すためだけに置く）。 -/
noncomputable opaque Implementation.observe : (impl : List Implementation) → (op : String) → (fs ps : List Factor) →
    Factor.Case fs → Factor.Case ps → Factor.Case fs :=
  fun _ _ _ _ c _ => c

/-- 実装全体が振る舞いを実現する。前提を満たすどの状態と引数の組を渡しても、実装全体が返す新たな状態が、期待値と同じ。
前提の外の組では、操作ができないので、照合しない。 -/
def Behavior.RealizedBy (b : Behavior) (impl : List Implementation) : Prop :=
  ∀ x : b.Case, Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expect x

/-- 実現しているなら、前提を満たすどの状態と引数の組を渡しても、観測は期待値と同じ。 -/
theorem Behavior.RealizedBy.observe_eq {b : Behavior} {impl : List Implementation} (h : b.RealizedBy impl)
    (x : b.Case) : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 = b.expect x :=
  h x

/-- 観測が期待値と違う、前提を満たす状態と引数の組が一つでもあれば、実装全体は振る舞いを実現していない。 -/
theorem Behavior.not_realizedBy_of_case {b : Behavior} {impl : List Implementation} (x : b.Case)
    (hc : Implementation.observe impl b.name b.factors b.params x.1.1 x.1.2 ≠ b.expect x) : ¬b.RealizedBy impl :=
  fun h => hc (h x)

/-! ## 観測される畳み込み

ユースケースは、始まりの状態に振る舞いを、それぞれ引数を渡して順に当てていく使い方である。実装全体で、列の操作を、
渡した引数で順に動かして着いた状態が、ユースケースの期待値と同じなら、実装全体はユースケースを実現している。 -/

/-- 一歩を観測する。実装全体 `impl` で、一歩の振る舞いの操作を、因子 `fs` の状態 `c` と、一歩で渡した引数で動かした新たな状態。 -/
noncomputable def UseCase.Step.observe (st : UseCase.Step) (impl : List Implementation) {fs : List Factor}
    (c : Factor.Case fs) : Factor.Case fs :=
  Implementation.observe impl st.behavior.name fs st.behavior.params c st.arg

/-- 観測される畳み込み。実装全体 `impl` で、始まりの状態から、列の操作を、渡した引数で順に動かして着いた状態。 -/
noncomputable def UseCase.observe (u : UseCase) (impl : List Implementation) : Factor.Case u.factors :=
  u.steps.foldl (fun s st => st.observe impl s) u.start

/-- 実装全体がユースケースを実現する。始まりの状態から、列の操作を、渡した引数で順に動かして着いた状態が、期待値と同じ。 -/
def UseCase.RealizedBy (u : UseCase) (impl : List Implementation) : Prop :=
  u.observe impl = u.expected

/-- 実現された振る舞いを、操作ができる（因子が合い、前提を満たす）状態に、引数を渡して当てると、観測は期待値を当てた結果と同じ。 -/
theorem Behavior.RealizedBy.observe_apply {b : Behavior} {impl : List Implementation} (h : b.RealizedBy impl)
    {fs : List Factor} {x : Factor.Case b.params} {c : Factor.Case fs} (ha : b.Allows x c) :
    Implementation.observe impl b.name fs b.params c x = b.apply x c := by
  obtain ⟨hf, g⟩ := ha
  subst hf
  rw [Behavior.apply_of_guard _ g]
  exact h ⟨(c, x), g⟩

/-- 列のどの振る舞いも実現されていて、道筋をたどれれば、観測される畳み込みは、期待値の畳み込みと同じ。列の長さについての帰納法による。
観測が期待値と同じと言えるのは前提を満たす組だけなので、道筋がどの一歩でも前提を満たすことを要る。 -/
theorem Behavior.foldl_observe {impl : List Implementation} {fs : List Factor} :
    ∀ (l : List UseCase.Step) (s : Factor.Case fs), (∀ st ∈ l, st.behavior.RealizedBy impl) → UseCase.WalksFrom l s →
      l.foldl (fun s st => st.observe impl s) s = l.foldl (fun s st => st.apply s) s
  | [], _, _, _ => rfl
  | st :: l, s, h, ⟨ha, hw⟩ => by
      simp only [List.foldl_cons]
      rw [UseCase.Step.observe, (h st List.mem_cons_self).observe_apply ha]
      exact Behavior.foldl_observe l _ (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')) hw

/-- 振る舞いと噛み合うユースケースは、列のどの振る舞いも実現されていれば、実現されている。
振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。噛み合うユースケースは、前提を満たす道筋だけを通るので、
前提の外の組を照合していなくても導ける。 -/
theorem UseCase.realizedBy_of_behaviors {u : UseCase} {impl : List Implementation} (hc : u.Coherent)
    (hb : ∀ b ∈ u.behaviors, b.RealizedBy impl) : u.RealizedBy impl := by
  unfold UseCase.RealizedBy UseCase.observe
  rw [Behavior.foldl_observe u.steps u.start (fun st h => hb st.behavior (List.mem_map.mpr ⟨st, h, rfl⟩)) hc.1]
  exact hc.2

/-! ## 成果物 -/

/-- 設計ルール。ソースが従う決まり。要件でも振る舞いでもない。
ルールは各ソースの書き方（コードとコメント）についての決まりなので、振る舞いと違いソース一つずつを相手にする。 -/
structure Rule where
  ConformedBy : Source → Prop  -- ソース一つがルールに適合する

/-- 設計ルールの出どころ。設計ルールは、要件か制約から決まる。 -/
inductive Rule.Basis where
  | requirement (r : Requirement)  -- 要件
  | constraint (c : Constraint)    -- 制約

/-- 置き場所。断面のファイル（地図の葉）で、事実を置ける所。ドキュメント・ソース・それ以外のどれかである。 -/
inductive Place where
  | document (d : Document)  -- ドキュメント
  | source (s : Source)      -- ソース
  | other (o : Other)        -- それ以外

/-- 成果物。開発者が作り、保守するもの。設計ルールも含める。
断面は、ディレクトリとファイルの地図（`Map`）として持つ。地図の葉は置き場所（ドキュメント・ソース・それ以外のどれか）で、
ドキュメント・ソース・それ以外の並びは、地図の葉から求める（同じものを別々に持たない）。
決定論的に生成され、手を加えないもの（`flake.lock`、`package-lock.json` など）は含めない。生成の入力には断面の外（その時点の上流）を
含めてよい。手を加えないので保守の対象でなく、入力から求まるので事実の置き場所でもないため。 -/
structure Artifact where
  requirements : List Requirement  -- 取り込まれた要件（すべてのかつ。要素一つが取り込みの単位）
  behaviors : List Behavior        -- 振る舞い
  map : Map Place                  -- 断面の地図（葉はドキュメント・ソース・それ以外）
  refs : List String → List (List String)  -- 道 `p` の置き場所が参照する置き場所の道（Lean の import と md の `sources`）
  rules : List Rule                -- 設計ルール
  needs : List Need                -- 要求
  derivedFrom : Requirement → List Need  -- 要件を導いた要求
  constraints : List Constraint    -- 制約
  ruleBasis : Rule → List Rule.Basis  -- 設計ルールを決めた要件と制約

/-- 仕様。成果物のうち、ファイルでないもの。どうあるべきかを言い、どう作ったか（ファイル）とは分ける。
変更の Task は仕様を変え、リファクタリングは仕様を変えない（`PullRequest.Keeps`）。何が作業を変更にするかを
仕様の一か所で決めておくと、仕様に加わったものも、リファクタリングは変えないことになる。
仕様もファイルも断面にあり、変更要件・縛り・前提・区域のような作業の側のものは、作業とともに履歴に溶ける。 -/
structure Artifact.Spec where
  requirements : List Requirement  -- 取り込まれた要件
  behaviors : List Behavior        -- 振る舞い
  rules : List Rule                -- 設計ルール
  needs : List Need                -- 要求
  derivedFrom : Requirement → List Need  -- 要件を導いた要求
  constraints : List Constraint    -- 制約
  ruleBasis : Rule → List Rule.Basis  -- 設計ルールを決めた要件と制約

/-- 成果物の仕様。 -/
def Artifact.spec (a : Artifact) : Artifact.Spec :=
  ⟨a.requirements, a.behaviors, a.rules, a.needs, a.derivedFrom, a.constraints, a.ruleBasis⟩

/-- 仕様が同じなら、仕様のどの部分も同じ。 -/
theorem Artifact.spec_eq_iff {a b : Artifact} :
    a.spec = b.spec ↔ a.requirements = b.requirements ∧ a.behaviors = b.behaviors ∧ a.rules = b.rules ∧
      a.needs = b.needs ∧ a.derivedFrom = b.derivedFrom ∧ a.constraints = b.constraints ∧
      a.ruleBasis = b.ruleBasis := by
  simp [Artifact.spec]

/-! ## 仕様のつながり

基礎は要求と制約。要求は、制約を満たす形でユースケースを実現する。要件は要求から導かれ、設計ルールは要件と制約から決まる。 -/

/-- 要件が要求から導かれている。どの要件も、断面にある要求を一つ以上指す（条件の段）。
要件の理由（誰の何のためか）が、過去の Issue を読まずに断面で分かる。 -/
def Artifact.Derived : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.requirements, ∃ n ∈ a.derivedFrom r, n ∈ a.needs

/-- 出どころが断面にある。要件なら取り込まれた要件に、制約なら断面の制約にある。 -/
def Rule.Basis.In (a : Artifact) : Rule.Basis → Prop
  | .requirement r => r ∈ a.requirements
  | .constraint c => c ∈ a.constraints

/-- 設計ルールが、要件と制約から決まっている。どの設計ルールも、断面にある要件か制約を一つ以上指す（条件の段）。
設計ルールの理由が、決めたときの Issue や PR を探さずに、断面のつながりで分かる。 -/
def Artifact.RulesGrounded : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.rules, ∃ b ∈ a.ruleBasis u, b.In a

/-- 断面の要求の語。 -/
def Artifact.needWords (a : Artifact) : List Documentation.Word :=
  a.needs.flatMap Need.words

/-- 上のコンテキスト `upper` が、断面の要求の語でできている。要件を書く「要求の言葉」の出どころが、要求であること。 -/
def Artifact.SpeaksNeeds (a : Artifact) (upper : DomainModeling.Context) : Prop :=
  ∀ w, w ∈ upper.words ↔ w ∈ a.needWords

/-- 断面の置き場所の並び。地図の葉（ファイル）を、地図の順に並べる。 -/
def Artifact.places (a : Artifact) : List Place :=
  a.map.files

/-- ドキュメント。地図の葉のうち、ドキュメントであるもの。 -/
def Artifact.documents (a : Artifact) : List Document :=
  a.places.filterMap fun | .document d => some d | _ => none

/-- 置き場所がソースなら、そのソース。 -/
def Place.source? : Place → Option Source
  | .source s => some s
  | _ => none

/-- ソース。地図の葉のうち、ソースであるもの。 -/
def Artifact.sources (a : Artifact) : List Source :=
  a.places.filterMap Place.source?

/-- それ以外。地図の葉のうち、ドキュメントでもソースでもないもの（人が書く設定、画像など）。 -/
def Artifact.others (a : Artifact) : List Other :=
  a.places.filterMap fun | .other o => some o | _ => none

/-- 実装全体。ソースのコードの並び。振る舞いは、これが実現する。 -/
def Artifact.code (a : Artifact) : List Implementation :=
  a.sources.flatMap Source.code

/-! ## 要求の実現

要求は、制約を満たす形で目的を実現する。目的はユースケースで実現されるので、実現したかは、
ユースケースの観測される畳み込みとの照合で決まる。 -/

/-- ユースケースが実現されている。要求 `n` のどのユースケースも、成果物 `a` の実装全体が実現している
（始まりの状態から列の操作を順に動かして、期待値に着く）。 -/
def Need.UseCaseRealizedIn (n : Need) (a : Artifact) : Prop :=
  ∀ u ∈ n.useCases, u.RealizedBy a.code

/-- `c.SatisfiedBy a` は「成果物 `a` が、制約 `c` を満たす」。 -/
opaque Constraint.SatisfiedBy : Constraint → Artifact → Prop

/-- 要求が実現されている。断面のすべての制約を満たす形で、ユースケースが実現されている。
制約は、特定の要求に付かず、断面に独立してあり、どの要求を実現するときにもかかる。
制約を破ってユースケースを実現しても、要求は実現されていない。 -/
def Need.Realized (n : Need) (a : Artifact) : Prop :=
  n.UseCaseRealizedIn a ∧ ∀ c ∈ a.constraints, c.SatisfiedBy a

/-- 断面の制約を一つでも破る成果物では、どの要求も実現されていない。制約が、特定の要求でなく、すべての要求にかかるため。 -/
theorem Need.not_realized_of_violates {a : Artifact} {c : Constraint} (hc : c ∈ a.constraints)
    (hv : ¬c.SatisfiedBy a) (n : Need) : ¬n.Realized a :=
  fun h => hv (h.2 c hc)

/-- 要求が実現されていれば、ほかの要求のユースケースが実現されている成果物では、その要求も実現されている。
制約を満たすかは、要求によらず成果物で決まるため。 -/
theorem Need.Realized.of_useCase {a : Artifact} {n m : Need} (h : n.Realized a) (hm : m.UseCaseRealizedIn a) :
    m.Realized a :=
  ⟨hm, h.2⟩

/-- ユースケースが振る舞いにある。どの要求のユースケースの列の振る舞いも、断面の振る舞いの一つである（条件の段）。
ユースケースが当てる振る舞いも、ほかの振る舞いと同じく、照合の対象になる。 -/
def Artifact.UseCasesBehave : Artifact → Prop :=
  Accepts fun a => ∀ n ∈ a.needs, ∀ u ∈ n.useCases, ∀ b ∈ u.behaviors, b ∈ a.behaviors

/-- ユースケースが振る舞いと噛み合う。どの要求のユースケースも、列の振る舞いの期待値を順に当てると、ユースケースの期待値に着く（条件の段）。
食い違うと、仕様が同じ使い方について二通りの終わりの状態を言うことになる。 -/
def Artifact.UseCasesCoherent : Artifact → Prop :=
  Accepts fun a => ∀ n ∈ a.needs, ∀ u ∈ n.useCases, u.Coherent

/-! ## 置き場所と事実 -/

opaque Fact.impl : NonemptyType

/-- 事実。断面のどこかに置かれる、一つの知識。 -/
abbrev Fact : Type := Fact.impl.type

instance : Nonempty Fact := Fact.impl.property

/-- `l.Has f` は「置き場所 `l` が、事実 `f` を持つ」。 -/
opaque Place.Has : Place → Fact → Prop

/-- 断面の置き場所は、成果物のドキュメント・ソース・それ以外のどれかである。 -/
theorem Artifact.mem_places (a : Artifact) (l : Place) :
    l ∈ a.places ↔
      (∃ d ∈ a.documents, l = .document d) ∨ (∃ s ∈ a.sources, l = .source s) ∨
        ∃ o ∈ a.others, l = .other o := by
  simp only [Artifact.documents, Artifact.sources, Artifact.others, List.mem_filterMap]
  constructor
  · intro h
    cases l with
    | document d => exact .inl ⟨d, ⟨_, h, rfl⟩, rfl⟩
    | source s => exact .inr (.inl ⟨s, ⟨_, h, rfl⟩, rfl⟩)
    | other o => exact .inr (.inr ⟨o, ⟨_, h, rfl⟩, rfl⟩)
  · rintro (⟨d, ⟨l', hl, he⟩, rfl⟩ | ⟨s, ⟨l', hl, he⟩, rfl⟩ | ⟨o, ⟨l', hl, he⟩, rfl⟩) <;>
      cases l' <;> simp_all [Place.source?]

/-! ## 抽象度

要件・設計ルールのようなどうあるべきかと、ソースのようなどう作ったかは、抽象度が違う。抽象度の高いものは、低いものをいくつも包み込む
（一つの要件を満たす実装は何通りもある）ので、抽象度の違うものが同じ事実になることはない。そこで、事実はどれか一つの抽象度に属するとし、
抽象度を事実の関数で持つ。 -/

/-- 事実の抽象度。大きいほど抽象的。 -/
opaque Fact.level : Fact → Nat

/-- 置き場所の抽象度。 -/
opaque Place.level : Place → Nat

/-- 抽象度が揃っている。断面のどの置き場所も、自分の抽象度の事実だけを持つ。
ドキュメントがソースを言い直すと、ドキュメントにソースの抽象度の事実が入り、揃わなくなる。 -/
def Artifact.Leveled (a : Artifact) : Prop :=
  ∀ l ∈ a.places, ∀ f, l.Has f → f.level = l.level

/-- 抽象度が揃った断面では、抽象度の違う二つの置き場所は、同じ事実を持たない。 -/
theorem Artifact.Leveled.not_has_of_level_ne {a : Artifact} (h : a.Leveled) {l m : Place}
    (hl : l ∈ a.places) (hm : m ∈ a.places) (hne : l.level ≠ m.level) (f : Fact) (hf : l.Has f) : ¬m.Has f :=
  fun hg => hne ((h l hl f hf).symm.trans (h m hm f hg))

/-- 抽象度が揃った断面で、ドキュメントの抽象度がソースより高ければ、二つは同じ事実を持たない。
ずれが起きても写しのずれではなく、正しさ（`Artifact.Correct`）や適合（`Artifact.Conforms`）の問題になる。 -/
theorem Artifact.Leveled.document_source {a : Artifact} (h : a.Leveled) {d : Document} {s : Source}
    (hd : d ∈ a.documents) (hs : s ∈ a.sources) (hlt : (Place.source s).level < (Place.document d).level)
    (f : Fact) (hf : (Place.document d).Has f) : ¬(Place.source s).Has f :=
  h.not_has_of_level_ne ((a.mem_places _).mpr (.inl ⟨d, hd, rfl⟩))
    ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) (Nat.ne_of_gt hlt) f hf

/-! ## 断面を読む

Issue と PR は差分で、何をどう変えたかを持つ。ドキュメントは断面で、今どうなっているかを持つ。
差分だけが残っていると、今の仕様を知るには差分を全部積み上げ直すしかない。そこで、仕様はドキュメントに正本を持ち、
ドキュメントは今の断面だけを書く。経緯や決定の記録は、リポジトリの記録（Issue・PR）に任せる。 -/

/-- 仕様の項目。ドキュメントに正本を持つべきもの。 -/
inductive Artifact.Spec.Item where
  | actor (x : Actor)             -- アクター
  | need (n : Need)               -- 要求
  | useCase (u : UseCase)         -- ユースケース
  | behavior (b : Behavior)       -- 期待される振る舞い
  | requirement (r : Requirement) -- 要件
  | constraint (c : Constraint)   -- 制約
  | rule (u : Rule)               -- 設計ルール

/-- 項目が言う事実。 -/
noncomputable opaque Artifact.Spec.Item.fact : Artifact.Spec.Item → Fact

/-- ユースケースは、要求と同じ抽象度にある（条件の段）。 -/
def Artifact.UseCasesLeveled : Artifact → Prop :=
  Accepts fun a => ∀ n ∈ a.needs, ∀ u ∈ n.useCases,
    (Artifact.Spec.Item.useCase u).fact.level = (Artifact.Spec.Item.need n).fact.level

/-- 断面のユースケース。要求が持つユースケース。 -/
def Artifact.useCases (a : Artifact) : List UseCase :=
  a.needs.flatMap (·.useCases)

/-- 断面のアクター。要求のユースケースに、主体や対象として語られるアクター。アクターは、ユースケースに語られることで断面にあるので、
成果物は別に持たない。 -/
def Artifact.actors (a : Artifact) : List Actor :=
  a.needs.flatMap fun n => n.actor :: n.objects

/-- 断面の仕様の項目（アクター・要求・ユースケース・期待される振る舞い・要件・制約・設計ルール）。 -/
def Artifact.specItems (a : Artifact) : List Artifact.Spec.Item :=
  a.actors.map .actor ++ a.needs.map .need ++ a.useCases.map .useCase ++ a.behaviors.map .behavior ++ a.requirements.map .requirement ++ a.constraints.map .constraint ++ a.rules.map .rule

/-- 仕様がドキュメントで読める。仕様のどの項目も、断面のドキュメントのどれかが持つ（条件の段）。
過去の Issue と PR を読まなくても、今の仕様が分かる。 -/
def Artifact.SpecDocumented : Artifact → Prop :=
  Accepts fun a => ∀ x ∈ a.specItems, ∃ d ∈ a.documents, (Place.document d).Has x.fact

/-- `f.Historical` は「事実 `f` が、断面ではなく、断面の移り変わりについての事実である」（経緯や決定の記録）。 -/
opaque Fact.Historical : Fact → Prop

/-- ドキュメントは今の断面だけを書く。どのドキュメントも、経緯や決定の記録を持たない（条件の段）。
経緯は、リポジトリの記録（Issue・PR）が持つ。 -/
def Artifact.DocumentsCurrent : Artifact → Prop :=
  Accepts fun a => ∀ d ∈ a.documents, ∀ f, (Place.document d).Has f → ¬f.Historical

/-- 抽象度が揃い、仕様がドキュメントで読め、仕様の項目がどのソースより抽象度が高ければ、仕様の項目はどれも、
ドキュメントに正本があり、ソースには写しがない。ドキュメントとソースのずれは、写しのずれではなく、正しさや適合の問題になる。 -/
theorem Artifact.SpecDocumented.not_in_sources {a : Artifact} (hl : a.Leveled) (hd : a.SpecDocumented)
    (habove : ∀ x ∈ a.specItems, ∀ s ∈ a.sources, (Place.source s).level < x.fact.level) :
    ∀ x ∈ a.specItems, (∃ d ∈ a.documents, (Place.document d).Has x.fact) ∧
      ∀ s ∈ a.sources, ¬(Place.source s).Has x.fact := by
  intro x hx
  refine ⟨hd x hx, fun s hs hf => ?_⟩
  have he := hl _ ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) _ hf
  exact absurd (habove x hx s hs) (by omega)

/-! ## 正しさと適合 -/

/-- `p.Holds a` は「葉の命題 `p` が、成果物 `a` で成り立つ」。成果物が要件を持つので、成果物の後に置く。 -/
opaque Proposition.Holds : Proposition → Artifact → Prop

/-- 要件が成り立つ。葉の命題がすべて成り立つ。要件は分けても、成果物の要件の並びも、すべてのかつなので、
どの要件も、葉の命題がすべて成り立つことに帰着する。 -/
def Requirement.Holds (r : Requirement) (a : Artifact) : Prop :=
  ∀ p ∈ r.atoms, p.Holds a

/-- 正しい。どの要件も成果物で成り立ち、どの振る舞いも実装全体（ソースのコード全体）が実現する。 -/
def Artifact.Correct : Artifact → Prop :=
  Accepts fun a =>
    (∀ r ∈ a.requirements, r.Holds a) ∧
      ∀ b ∈ a.behaviors, b.RealizedBy a.code

/-- 適合する。どのソースも（コードもコメントも）、すべての設計ルールに適合する。 -/
def Artifact.Conforms : Artifact → Prop :=
  Accepts fun a => ∀ r ∈ a.rules, ∀ s ∈ a.sources, r.ConformedBy s

/-- 正しい成果物で、ユースケースが振る舞いにあり、振る舞いと噛み合えば、どの要求のユースケースも実現されている。
振る舞いの照合を畳み込むと、ユースケースの実現、ひいては要求の実現（`Need.Realized`）の根拠になる。 -/
theorem Artifact.Correct.useCaseRealized {a : Artifact} (h : a.Correct) (hu : a.UseCasesBehave)
    (hc : a.UseCasesCoherent) : ∀ n ∈ a.needs, n.UseCaseRealizedIn a :=
  fun n hn u hu' => UseCase.realizedBy_of_behaviors (hc n hn u hu') fun b hb => h.2 b (hu n hn u hu' b hb)

/-! ## SSoT

同じ事実が、独立に書き換えられる二か所に置かれると、片方だけが直されてずれる。問題は二か所にあることではなく、ずれ得ることである。
ずれない写しは問題にならず、ずれ得る写しも理由があれば認める。SSoT は、誰が読むかによらず成果物を見れば決まるので、
開発者ではなく成果物の性質として、`Artifact.Correct`・`Artifact.Conforms` と並べて置く。 -/

/-- `c.DerivedFrom o` は「置き場所 `c` が、置き場所 `o` から機械的に求まる」。 -/
opaque Place.DerivedFrom : Place → Place → Prop

/-- `a.ChecksMatch o c` は「置き場所 `o` と `c` の一致が、断面 `a` の中で確かめられている」（一致を確かめる検査が断面にある）。 -/
opaque Artifact.ChecksMatch : Artifact → Place → Place → Prop

/-- `c.Cites o j` は「写し `c` が、正本 `o` と、そうあり続ける理由 `j` を、自分の中に持つ」。
この理由は写しのそばに置く事実で、写しを入れた PR に書く「その時点の理由」とは別の事実である。 -/
opaque Place.Cites : Place → Place → Justification → Prop

/-- ずれない写し。写し `c` が、正本 `o` から機械的に求まり、一致が断面の中で確かめられている。ずれないので、逸脱ではない。 -/
def Artifact.SyncedCopy (a : Artifact) (o c : Place) : Prop :=
  c.DerivedFrom o ∧ a.ChecksMatch o c

/-- 理由つきの写し。断面にある写し `c` が、断面にある正本 `o` と、そうあり続ける理由を、自分の中に持つ。ずれ得るので、逸脱である。 -/
def Artifact.JustifiedCopy (a : Artifact) (o c : Place) : Prop :=
  o ∈ a.places ∧ c ∈ a.places ∧ ∃ j, c.Cites o j

/-- SSoT に従う。同じ事実を持つ二つの置き場所が、同じものか、一方が他方のずれない写しであるか、
一方が他方の理由つきの写しとして、そうあり続ける理由を持つ（逸脱の段）。
同じ中身のファイルが二つあっても別の置き場所なので、置き場所は値ではなく、断面の中の位置で比べる。 -/
def Artifact.SingleSource (a : Artifact) : Prop :=
  ∀ (i j : Fin a.places.length) (f : Fact), a.places[i].Has f → a.places[j].Has f →
    Admits (i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i])
      fun r => a.places[j].Cites a.places[i] r ∨ a.places[i].Cites a.places[j] r

/-- 抽象度が揃った断面では、SSoT は同じ抽象度の置き場所どうしだけで問えばよい。抽象度の違う置き場所は、同じ事実を持たないため。 -/
theorem Artifact.singleSource_iff_of_leveled {a : Artifact} (h : a.Leveled) :
    a.SingleSource ↔ ∀ (i j : Fin a.places.length) (f : Fact), a.places[i].level = a.places[j].level →
      a.places[i].Has f → a.places[j].Has f →
      Admits (i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i])
        fun r => a.places[j].Cites a.places[i] r ∨ a.places[i].Cites a.places[j] r := by
  constructor
  · intro hs i j f _ hi hj
    exact hs i j f hi hj
  · intro hs i j f hi hj
    exact hs i j f ((h _ (List.getElem_mem _) f hi).symm.trans (h _ (List.getElem_mem _) f hj)) hi hj

/-- 逸脱がなければ（理由つきの写しがなければ）、SSoT に従う断面では、同じ事実を持つ二つの置き場所は、
同じものか、一方が他方のずれない写しである。 -/
theorem Artifact.SingleSource.synced_of_no_justified {a : Artifact} (h : a.SingleSource)
    (hn : ∀ o c, ¬a.JustifiedCopy o c) (i j : Fin a.places.length) (f : Fact)
    (hi : a.places[i].Has f) (hj : a.places[j].Has f) :
    i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i] := by
  rcases h i j f hi hj with hp | ⟨r, hr | hr⟩
  · exact hp
  · exact absurd ⟨List.getElem_mem _, List.getElem_mem _, r, hr⟩ (hn _ _)
  · exact absurd ⟨List.getElem_mem _, List.getElem_mem _, r, hr⟩ (hn _ _)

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

/-! ## 区域

区域（`Map.Zone`）は、断面の地図の節（ディレクトリかファイル）の並びで、触れてよい場所を渡すのに使う。
節は根からの名前の道で指すので、どの時点の断面にも当てられる。 -/

/-- 区域の置き場所。区域の節が指すファイル（`Map.Zone.files`）を、地図の順に並べたもの。 -/
noncomputable def Artifact.zonePlaces (a : Artifact) (z : Map.Zone) : List Place :=
  z.files a.map

/-- 区域の外で一致する。二つの断面の、区域の外の置き場所が同じ（同じ道に同じ置き場所が、同じ順に並ぶ）。 -/
def Artifact.SameOutside (z : Map.Zone) (a b : Artifact) : Prop :=
  z.SameOutside a.map b.map

/-- 区域のソース。区域の置き場所のうち、ソースであるもの。 -/
noncomputable def Artifact.zoneSources (a : Artifact) (z : Map.Zone) : List Source :=
  (a.zonePlaces z).filterMap Place.source?

/-- 区域の外のソース。区域の外の置き場所のうち、ソースであるもの。 -/
noncomputable def Artifact.outsideSources (a : Artifact) (z : Map.Zone) : List Source :=
  (z.outsideFiles a.map).filterMap Place.source?

/-- 区域の外で一致する二つの断面は、区域の外のソースが同じ。 -/
theorem Artifact.SameOutside.outsideSources_eq {z : Map.Zone} {a b : Artifact} (h : Artifact.SameOutside z a b) :
    a.outsideSources z = b.outsideSources z := by
  simp only [Artifact.outsideSources, Map.Zone.outsideFiles]
  rw [show z.outside a.map = z.outside b.map from h]

/-- 断面全体を区域にすれば、区域の置き場所は、断面の置き場所すべてである。 -/
theorem Artifact.zonePlaces_whole (a : Artifact) : a.zonePlaces Map.Zone.whole = a.places :=
  Map.Zone.files_whole a.map

/-- 断面全体を区域にすれば、どの二つの断面も、区域の外で一致する。 -/
theorem Artifact.sameOutside_whole (a b : Artifact) : Artifact.SameOutside Map.Zone.whole a b :=
  Map.Zone.sameOutside_whole a.map b.map

/-! ## 変更 -/

/-- ファイル。断面の地図。葉はドキュメント・ソース・それ以外のどれか。PR が変えるのは、断面のこの部分である。 -/
structure Artifact.Files where
  map : Map Place  -- 断面の地図
  refs : List String → List (List String)  -- 置き場所の参照（`Artifact.refs`）

/-- 差分。操作ではなく前後の組にするのは、どの成果物に対する差分かを自分で示すため。 -/
structure Artifact.Diff where
  before : Artifact  -- 変更前
  after : Artifact   -- 変更後

/-- 変更要件。仕様をどう変えるか。ファイル（ドキュメント・ソース・それ以外）の変更は持たない。
変更前の状態を持たず変え方として持つのは、どの時点の成果物にも当てられるようにするため。
理由は差の正当化ではなく、要求の価値を述べる。
提案する要件は、変え方とは別に要件として持つ。変え方は、どの時点の要件の並びに当てても、提案する要件を加える。 -/
structure Artifact.ChangeRequest where
  proposed : List Requirement                         -- 提案する要件
  requirements : List Requirement → List Requirement  -- 要件の変え方
  proposed_mem : ∀ rs, ∀ r ∈ proposed, r ∈ requirements rs  -- 変え方は、提案する要件を加える
  behaviors : List Behavior → List Behavior           -- 振る舞いの変え方
  rules : List Rule → List Rule                       -- 設計ルールの変え方
  needs : List Need → List Need                       -- 要求の変え方
  derivedFrom : (Requirement → List Need) → Requirement → List Need  -- 要件を導いた要求の変え方
  constraints : List Constraint → List Constraint     -- 制約の変え方
  ruleBasis : (Rule → List Rule.Basis) → Rule → List Rule.Basis  -- 設計ルールの出どころの変え方
  justification : Justification                       -- なぜこの変更を求めるか

/-- 変更要件が提案する要件の葉。満たされたかは、葉の命題一つずつで判断できる。 -/
def Artifact.ChangeRequest.atoms (cr : Artifact.ChangeRequest) : List Proposition :=
  (cr.proposed.map Requirement.atoms).flatten

/-- 詰め終わった。提案する要件の葉がどれも形式的に検証できる。 -/
def Artifact.ChangeRequest.Refined (cr : Artifact.ChangeRequest) : Prop :=
  ∀ p ∈ cr.atoms, p.Formal

/-- 要件一つずつが、使う人から見た要求の言葉（上のコンテキスト `upper`）で書かれている。
層で横に分けると内部の振る舞いの言葉になり、満たしても困りごとがどう解消するかが見えにくい。 -/
def Artifact.ChangeRequest.RequestWorded (cr : Artifact.ChangeRequest)
    (upper : Knowledge.DomainModeling.Context) : Prop :=
  ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ upper.words

/-- 上のコンテキストが断面の要求の語でできていれば、要求の言葉で書かれているとは、要件の葉の語がどれも要求の語であること。 -/
theorem Artifact.ChangeRequest.requestWorded_iff_of_speaksNeeds {a : Artifact} {upper : DomainModeling.Context}
    (h : a.SpeaksNeeds upper) (cr : Artifact.ChangeRequest) :
    cr.RequestWorded upper ↔ ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ a.needWords := by
  unfold Artifact.ChangeRequest.RequestWorded
  exact forall₂_congr fun _ _ => forall₂_congr fun w _ => h w

/-- 変更要件を当てた成果物。適用先 `a` に変更要件 `cr` を当て、ファイルを `fs` にしたもの。 -/
def Artifact.ChangeRequest.apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) : Artifact :=
  { requirements := cr.requirements a.requirements
    behaviors := cr.behaviors a.behaviors
    map := fs.map
    refs := fs.refs
    rules := cr.rules a.rules
    needs := cr.needs a.needs
    derivedFrom := cr.derivedFrom a.derivedFrom
    constraints := cr.constraints a.constraints
    ruleBasis := cr.ruleBasis a.ruleBasis }

/-- 変更要件を、仕様に当てたもの。 -/
def Artifact.ChangeRequest.applySpec (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Artifact.Spec :=
  ⟨cr.requirements s.requirements, cr.behaviors s.behaviors, cr.rules s.rules, cr.needs s.needs,
    cr.derivedFrom s.derivedFrom, cr.constraints s.constraints, cr.ruleBasis s.ruleBasis⟩

/-- 変更要件を当てた成果物の仕様は、変更要件を仕様に当てたもの。 -/
theorem Artifact.ChangeRequest.spec_apply (cr : Artifact.ChangeRequest) (a : Artifact) (fs : Artifact.Files) :
    (cr.apply a fs).spec = cr.applySpec a.spec :=
  rfl

/-- 設計ルールを変える。仕様 `s` に当てると、設計ルールか、その出どころが変わる。
設計ルールは、要件を実現するときの枠なので、変えるには、変更要件がそれを明示的に求めていなければならない（`PullRequest.RulesRequested`）。 -/
def Artifact.ChangeRequest.ChangesRules (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Prop :=
  cr.rules s.rules ≠ s.rules ∨ cr.ruleBasis s.ruleBasis ≠ s.ruleBasis

/-- 何も変えない変更要件。何も提案せず、仕様をそのままにする。理由 `j` だけを持つ。 -/
def Artifact.ChangeRequest.keep (j : Justification) : Artifact.ChangeRequest where
  proposed := []
  requirements := id
  proposed_mem := by simp
  behaviors := id
  rules := id
  needs := id
  derivedFrom := id
  constraints := id
  ruleBasis := id
  justification := j

/-- 何も変えない変更要件は、仕様をそのままにする。 -/
theorem Artifact.ChangeRequest.applySpec_keep (j : Justification) (s : Artifact.Spec) :
    (Artifact.ChangeRequest.keep j).applySpec s = s :=
  rfl

/-- 変更要件を当てた成果物は、提案した要件を、取り込まれた要件として持つ。 -/
theorem Artifact.ChangeRequest.proposed_mem_apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) {r : Requirement} (hr : r ∈ cr.proposed) :
    r ∈ (cr.apply a fs).requirements :=
  cr.proposed_mem a.requirements r hr

end Knowledge.Development
