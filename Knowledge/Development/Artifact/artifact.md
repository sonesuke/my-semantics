---
type: concept
title: 成果物
description: 開発者が作り保守するもの。リポジトリの断面として扱い、要件・振る舞い・ファイル（事実の置き場所）・設計ルールからなる。正しさ・適合・SSoT を問え、よく構造化されているか・よく地図になっているかを程度として問える。
tags: [development, artifact]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 成果物

成果物（`Artifact`）は、開発者が作り、保守するもの。リポジトリの断面（ある時点のブランチの中身）として扱う。次のものからなる。

| 構成 | 意味 | 何と関係するか |
| --- | --- | --- |
| 取り込まれた要件（`Artifact.requirements`） | 成果物が満たすべき条件（[要件](../Requirement/requirement.md)） | 成果物で成り立つ |
| 振る舞い（`Behavior`） | 成果物が何をするか | 実装全体（`Artifact.code`）が振る舞いを実現する |
| 断面の地図（`Artifact.map`） | ディレクトリとファイルの[地図](../../InformationArchitecture/Map/map.md)。葉は置き場所（`Place`）で、ドキュメント・ソース・それ以外のどれか | |
| 設計ルール（`Rule`） | ソースが従う決まり。要件でも振る舞いでもない | ソース一つずつがルールに適合する |

ドキュメント（`Artifact.documents`、[文書](../../Documentation/Document/document.md)）・ソース（`Artifact.sources`、宣言のブロックの木）・それ以外（`Artifact.others`、`Other`。人が書く設定 `Config` と、画像など `Media`）の並びは、地図の葉から求める。同じものを別々に持たない。

成果物が持つ要件は、PR で取り込まれた要件である。要件が成果物で成り立つか（`Requirement.Holds`）は、葉の命題がすべて成り立つか（`Proposition.Holds`）で決まり、成果物について言うので、ここに置く。

## ソース

ソース（`Source`）は、同じ一つの文章を、人と機械の両方が読むもの。人には宣言の[ブロックの木](../../InformationArchitecture/Block/block.md)（`Source.blocks`）として、機械には実行するコードとして読まれる。人向けの説明と機械向けのコードを別々に書けば写しになるが、一つの文章を両方に読ませることで、それを避けている。だから、コードの本文も人が読める形で書く必要があり、よく構造化されていることがコードにもそのまま当てはまる。成果物は、ソースの並び（`Artifact.sources`）を持つ。ソースは[文書](../../Documentation/Document/document.md)の一種ではないが、文書と同じく人が読むもの（ブロックの木）の一種である。

| ブロックの部分 | ソースでは |
| --- | --- |
| 見出し（`Source.Heading`） | 宣言の形（`Source.Form`、主張・定義など）と、名前と型（コード）と、docstring（コメント） |
| 中身（`Source.Body`） | 本文のコードと、本文の中のコメント（`--`） |
| 読ませるか | 宣言の形が表す（`Source.Form.intent`）。どのブロックも、形どおりに読ませるかを持つ（`Source.Block.Formed`） |

宣言の形は、ソースが Lean に限らないので、言語のキーワードではなく、言語によらない分類で定める。どの形も読ませるかが決まっているので、形どおりのブロックは、読ませるかが読み取れる（`Source.Block.intent_isSome_of_formed`）。

| 形 | 中身 | 読ませるか | Lean での例 |
| --- | --- | --- | --- |
| 主張（`claim`） | 証明 | 読ませない。主張が証明の要約 | `theorem` |
| 定義（`definition`） | 定義の式 | 読ませない。docstring が意味を要約し、本文はその形式化 | `def`・`abbrev` |
| 中身のない宣言（`declaration`） | なし | 読ませない。読む本文がない | `opaque` |
| 実現と例（`witness`） | 実現・例 | 読ませない。名前と型で足りる | `instance`・`example` |
| 型の宣言（`type`） | フィールド・構成子 | 読ませる。それ自体が中身 | `structure`・`inductive` |

- 読ませない形では、見出し（名前と型と docstring）が本文を要約しているかが問われる。主張は、主張そのものが要約なので docstring がなくても要約になるが、定義は、名前と型だけでは意味を言い切れないことが多く、docstring が要約を受け持つ。

- docstring と本文の中のコメントは違う。docstring は見出しの一部で、中身の要約が役目なので、コードの言っていることを言い直してよく、そうあり続ける理由も持つ。本文の中のコメントは中身の一部で、中身を読む人のためのもの。
- 見出しで使っている語（`Source.Heading.words`）は名前と型と docstring から、中身で使っている語（`Source.Body.words`）は本文のコードとコメントから読み取る。見出しと中身を別のコンテキストの言葉で書くこと（縦の境界、[コンテキストと境界](../../DomainModeling/domain-modeling.md)）を見るのに使う。
- ソースのコード（`Source.code`）は、どのブロックの、名前と型と本文のコード。ソースのコメント（`Source.comments`）は、どのブロックの、docstring と本文の中のコメント。

コードとコメントは、扱いが分かれる。

| | コード | コメント |
| --- | --- | --- |
| 振る舞いを実現する | する | しない |
| 設計ルールに適合する | する | する |
| 開発者が読む費用がかかる（[開発者](../Developer/developer.md)） | かかる | かかる |

振る舞いは複数の実装の協調で実現されるので、ソースのコード全体（実装全体、`Artifact.code`）を相手にする。設計ルールは各ソースの書き方の決まりなので、ソース一つずつ（コードとコメント）を相手にする。

## 断面と置き場所

断面は、ディレクトリとファイルの[地図](../../InformationArchitecture/Map/map.md)（`Artifact.map`）として持つ。地図の葉（ファイル）は、ドキュメント・ソース・それ以外のどれかである。それ以外は、人が書く設定と、画像などである。

決定論的に生成され、手を加えないもの（`flake.lock`、`package-lock.json` など）は、成果物に含めない。生成の入力には、断面の外（その時点の上流）を含めてよい。手を加えないので保守の対象ではなく、入力から求まるので事実の置き場所でもないためである。

置き場所（`Place`）は、ドキュメント・ソース・それ以外のどれかである。断面の置き場所の並び（`Artifact.places`）は、地図の葉を地図の順に並べたもので、その要素はどれも、成果物のドキュメント・ソース・それ以外のどれかである（`Artifact.mem_places`）。

置き場所は、事実（`Fact`）を持つ（`Place.Has`）。同じ事実が、どの置き場所にあるかを言えるようにするためである。

## 正しさと適合と SSoT

成果物については、三つの性質を問える（程度として問える、よく構造化されていることと、よく地図になっていることは、下で述べる）。

- 正しい（`Artifact.Correct`）：どの要件も成果物で成り立ち、どの振る舞いも実装全体が実現する。
- 適合する（`Artifact.Conforms`）：どのソースも（コードもコメントも）、すべての設計ルールに適合する。
- SSoT に従う（`Artifact.SingleSource`）：同じ事実を持つ二つの置き場所が、同じものか、ずれない写しであるか、理由つきの写しとして理由を持つ（下の「SSoT」）。

正しいことと適合することは条件の段（`Accepts`）、SSoT は逸脱＋理由の段（`Admits`）にある（[規則の強さ](../../Discipline/discipline.md)）。正しくない成果物や、ルールに違反している成果物は、理由を書いても受け入れない。

どれも成果物が持つかもしれないし持たないかもしれない性質で、構造体のフィールドにはしない。バグのある成果物や、ルールに違反している成果物、写しがずれ得る成果物も表せるようにするためである。

### SSoT

同じ事実が、独立に書き換えられる二か所に置かれると、片方だけが直されてずれる。問題は二か所にあることではなく、ずれ得ることである。ずれない写しは問題にならず、ずれ得る写しも、理由があれば認める。

| 同じ事実を持つ二つの置き場所 | 意味 | 逸脱か |
| --- | --- | --- |
| 同じもの | 断面の中の同じ位置 | ― |
| ずれない写し（`Artifact.SyncedCopy`） | 写しが正本から機械的に求まり（`Place.DerivedFrom`）、一致が断面の中で確かめられている（`Artifact.ChecksMatch`） | 逸脱ではない |
| 理由つきの写し（`Artifact.JustifiedCopy`） | 写しが、正本と、そうあり続ける理由（[理由](../../Discipline/Justification/justification.md)）を、自分の中に持つ（`Place.Cites`） | 逸脱である |

- SSoT は逸脱＋理由の段の規則である（`Admits`、[規則の強さ](../../Discipline/discipline.md)）。同じものか、ずれない写しであることが満たすべき規則で、写しのそばに置いた理由（`Place.Cites`）が、満たさない理由にあたる。
- 置き場所は値ではなく、断面の中の位置で比べる。同じ中身のファイルが二つあっても、別の置き場所だからである。
- 写しのそばに置く理由は「そうあり続ける理由」で、写しを入れた PR に書く「その時点の理由」とは別の事実である。理由つきの写しを入れることは、PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「写しの逸脱」）。
- SSoT は、誰が読むかによらず、成果物を見れば決まる。そのため、[開発者](../Developer/developer.md)ではなく、成果物の性質として置く。
- 理由つきの写しがなければ、SSoT に従う断面では、同じ事実を持つ二つの置き場所は、同じものか、ずれない写しである（`Artifact.SingleSource.synced_of_no_justified`）。

## よく構造化されていること

よく構造化されていること（`Artifact.WellStructured`）は、どのドキュメントの節の木と、どのソースの宣言の木の、どのブロックも、よく構造化されている（`Block.WellStructured`、[ブロックの木](../../InformationArchitecture/Block/block.md)）ことである。ドキュメントもソースも人が読むもの（ブロックの木）なので、同じ性質を問う。

- 成果物が満たすべき性質だが、SSoT と違い、外れるのに理由が要るルールではなく、程度の問題である。
- 新しい量は作らず、その程度は読む費用の差として表れる。よく構造化された読ませないブロックを読む費用は、見出しを読む費用に等しい（`Block.cost_of_wellStructured`）。ソースでは、そうしたブロックは、同じ見出しのどのブロックより読む費用が大きくない（`Developer.blockCost_of_wellStructured`、[開発者](../Developer/developer.md)）。
- 誰が読むかによらず、成果物を見れば決まるので、成果物の性質として置く。

読ませるかは、ソースとドキュメントで決め方が違う。

| | 読ませるかを決めるもの | 要約を受け持つもの |
| --- | --- | --- |
| ソース | 宣言の形（`Source.Block.Formed`）。主張（`theorem`）は主張で、定義（`def`）は docstring で止まれる | 宣言の見出し（名前と型と docstring） |
| ドキュメント（md） | 書式の決まり：見出しは読ませる（道しるべ、`Artifact.DocumentsGuide`） | ファイルの説明（OKF の `description`） |

- 見出しで要点を言い切って中身を省けるようにする書き方（読ませない）は、ソースの宣言が担う。md の見出しは、中身の答える問いや話題を示して、本文へ案内する。
- 見出しが読ませるドキュメントは、よく構造化されている（`Artifact.documents_wellStructured`）。

## よく地図になっていること

よく地図になっていること（`Artifact.WellMapped`）は、次の二つが成り立つことである（[地図](../../InformationArchitecture/Map/map.md)）。

- 内部：断面の地図のどの節も、よく地図になっている（`Map.WellMapped`、名前が一段下を要約している）。節の内部の振る舞いは、構成要素で説明できる。
- 外部：どの置き場所も、使う先（`Place.uses`）が、根からその置き場所まで下りる途中で各段に見た節の表である（`Map.UsesSeen`）。節の外部の振る舞いは、兄弟で説明できる。フォルダの表（`Place.face`）は、フォルダの外に公開するために置いたもの（入口）で、そのフォルダの `index.md` と `Model.lean` と説明の md である。`index.md` は、OKF の仕様がトピックの入口と定めている。Lean にはフォルダの入口の仕様がないので、`Model.lean` と説明の md を表とすることは、このリポジトリで決める。Lean の import は、使う関係の実現の一つである。md のリンクは、読む人を別の説明へ案内するもので、使うではない。リンク先がなくても、リンクした md の説明は成り立つためである。md の `sources`（その説明の正本）は、使うである。正本がなければ、その説明は成り立たないためである。

- よく構造化されていることと同じく、外れるのに理由が要るルールではなく、程度の問題である。その程度は、探す費用の差（`Map.Searcher.searchCost_of_wellMapped`）と、節を理解する費用の差（`Map.Searcher.understandCost_of_usesSeen`・`Map.Searcher.findCost_of_not_seen`）として表れる。
- 誰が探すかによらず、成果物を見れば決まるので、成果物の性質として、`Artifact.WellStructured` と並べて置く。
- ファイルまでは探す費用（よく地図になっていること）が、ファイルの中は読む費用（よく構造化されていること）が効き、両者はファイルでつながる。
- 絞っても見落とさないこと（`Map.Exhaustive`）は、事実をどこに置くかの問題で、SSoT の側の問題である。地図では仮定として置いている。外部の側は、事実ではなく置き場所がどこを使っているかを問うので、成果物を見れば決まり、よく地図になっていることに入れる。

## 区域

区域は、断面の地図の節（ディレクトリかファイル）の並び（`Map.Zone`、[地図](../../InformationArchitecture/Map/map.md)）で、触れてよい場所を渡すのに使う（Issue の区域 `Issue.zone`、[Issue](../Issue/issue.md)）。節は根からの名前の道で指すので、どの時点の断面にも当てられる。

- 区域の置き場所（`Artifact.zonePlaces`）は、区域の節が指すファイル（`Map.Zone.files`）を、地図の順に並べたものである。
- 区域のソース（`Artifact.zoneSources`）は、区域の置き場所のうち、ソースであるもの（`Place.source?`）。区域の外のソース（`Artifact.outsideSources`）は、区域の外の置き場所のうち、ソースであるもの。区域の中と外は断面のファイルを分けるので、ソースの費用は区域の中と外の和に分かれる（`Artifact.sourceCost_split`、[開発者](../Developer/developer.md)）。区域の外で一致する二つの断面は、区域の外のソースが同じ（`Artifact.SameOutside.outsideSources_eq`）。
- 二つの断面が区域の外で一致する（`Artifact.SameOutside`）とは、区域の外の置き場所が同じ（同じ道に同じ置き場所が、同じ順に並ぶ）ことである。
- 断面全体を区域にすれば、区域の置き場所は断面の置き場所すべてで（`Artifact.zonePlaces_whole`）、どの二つの断面も区域の外で一致する（`Artifact.sameOutside_whole`）。

## 変更要件

変更要件（`Artifact.ChangeRequest`）は、要件・振る舞い・設計ルールをどう変えるかを持つ。ファイル（`Artifact.Files`、断面の地図）の変更は持たない。変更前の状態ではなく変え方（関数）として持つので、どの時点の成果物にも当てられる（`Artifact.ChangeRequest.apply`）。Issue と PR の範囲は、この変更要件を持つ（[Issue](../Issue/issue.md)、[PR](../PullRequest/pull-request.md)）。

変更要件は、提案する要件（`Artifact.ChangeRequest.proposed`）も、変え方とは別に、要件として持つ。要件の変え方は、どの時点の要件の並びに当てても、提案する要件を加える（`Artifact.ChangeRequest.proposed_mem`）。そのため、変更要件を当てた成果物は、提案した要件を取り込まれた要件として持つ（`Artifact.ChangeRequest.proposed_mem_apply`）。変え方は、ほかの要件を外すこともできる。

何も変えない変更要件（`Artifact.ChangeRequest.keep`）は、何も提案せず、要件・振る舞い・設計ルールを、どれもそのままにする。理由だけを持つ。リファクタリングの Issue の変更要件は、これになる（[Issue](../Issue/issue.md)）。
