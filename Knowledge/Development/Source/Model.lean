import Knowledge.Documentation.Model
import Knowledge.InformationArchitecture.Model

/-! # ソースのモデル

ソースと、それ以外のファイル。どちらも成果物の断面の地図の葉（置き場所）になる。 -/

namespace Knowledge.Development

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

end Knowledge.Development
