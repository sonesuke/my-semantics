---
type: concept
title: 成果物
description: 開発者が作り保守するもの。リポジトリの断面として扱い、要件・振る舞い・ファイル（事実の置き場所）・設計ルールからなる。正しさ・適合・SSoT を問え、よく構造化されているか・よく地図になっているかを程度として問える。
tags: [development, artifact]
sources:
  - resource: ./Model.lean
  - resource: ./Reader.lean
  - resource: ./Genre.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 成果物

成果物（`Artifact`）は、開発者が作り、保守するもの。リポジトリの断面（ある時点のブランチの中身）として扱う。[要求](../Need/need.md)・[制約](../Constraint/constraint.md)・取り込まれた[要件](../Requirement/requirement.md)・振る舞い・断面の[地図](../../InformationArchitecture/Map/map.md)（葉はドキュメント・ソース・それ以外のファイル）・設計ルールからなる。

## Lean で読むもの

`Model.lean` に、次の順で置いている。仕様のドキュメントの読者は `Reader.lean` に、種類は `Genre.lean` に置く。

- ソース：`Implementation`・`Comment`・`Source.Form`・`Source.Form.intent`・`Source.Heading`・`Source.Body`・`Source.Block`・`Source.Block.Formed`・`Source`・`Source.code`・`Source.comments` など
- それ以外のファイル：`Config`・`Media`・`Other`
- 観測される振る舞い（期待される振る舞いは[振る舞い](../Behavior/behavior.md)）：`Implementation.observe`・`Behavior.RealizedBy`・`Behavior.RealizedBy.observe_eq`・`Behavior.not_realizedBy_of_case`
- 観測される畳み込み（ユースケースは[ユースケース](../UseCase/use-case.md)）：`UseCase.observe`・`UseCase.RealizedBy`・`Behavior.RealizedBy.observe_apply`・`Behavior.foldl_observe`・`UseCase.realizedBy_of_behaviors`
- 成果物：`Rule`・`Rule.Basis`・`Place`・`Artifact`・`Artifact.Spec`・`Artifact.spec`・`Artifact.spec_eq_iff`・`Artifact.Derived`・`Rule.Basis.In`・`Artifact.RulesGrounded`・`Artifact.needWords`・`Artifact.SpeaksNeeds`・`Artifact.places`・`Artifact.documents`・`Artifact.sources`・`Artifact.others`・`Artifact.code`
- 要求の実現：`Need.UseCaseRealizedIn`・`Constraint.SatisfiedBy`・`Need.Realized`・`Need.not_realized_of_violates`・`Need.Realized.of_useCase`・`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`
- 置き場所と事実：`Fact`・`Place.Has`・`Artifact.mem_places`
- 抽象度：`Fact.level`・`Place.level`・`Artifact.Leveled`・`Artifact.Leveled.not_has_of_level_ne`・`Artifact.Leveled.document_source`
- 断面を読む：`Artifact.Spec.Item`・`Artifact.Spec.Item.fact`・`Artifact.UseCasesLeveled`・`Artifact.useCases`・`Artifact.actors`・`Artifact.specItems`・`Artifact.SpecDocumented`・`Fact.Historical`・`Artifact.DocumentsCurrent`・`Artifact.SpecDocumented.not_in_sources`
- 仕様のドキュメントの読者（`Reader.lean`）：`Artifact.Spec.reader`・`Artifact.Spec.Reader.purpose`・`Artifact.Spec.Item.question` と、読者の問い（`Artifact.Spec.Reader.Question.*`）
- 仕様のドキュメントの種類（`Genre.lean`）：`Artifact.Spec.Kind`・`Artifact.Spec.Item.kind`・`Artifact.Spec.Kind.genre`・`Artifact.Spec.Item.question_answered`・`Artifact.Spec.Kind.Holds`・`Artifact.Spec.Item.StatedIn`・`Artifact.Spec.Item.PlacedIn`・`Artifact.SpecInGenres`・`Artifact.SpecInGenres.specDocumented`・`Artifact.SpecInGenres.derived`、働き（`Artifact.Spec.Move.*`）
- 仕様のドキュメントの参照（`Genre.lean`）：`Artifact.Spec.Kind.rank`・`Artifact.Spec.Item.ReferredBy`・`Artifact.Spec.Item.RefersTo`・`Artifact.SpecReferencesDown`・`Artifact.SpecReferencesDown.rank_lt`・`Artifact.SpecReferencesDown.mem`・`Artifact.SpecReferencesDown.useCase_not_rule`・`Artifact.SpecReferencesDown.not_rule`・`Artifact.SpecReferencesDown.acyclic`・`Artifact.SpecReferencesDown.not_copy`
- 正しさと適合：`Proposition.Holds`・`Requirement.Holds`・`Artifact.Correct`・`Artifact.Conforms`・`Artifact.Correct.useCaseRealized`
- SSoT：`Place.DerivedFrom`・`Artifact.ChecksMatch`・`Place.Cites`・`Artifact.SyncedCopy`・`Artifact.JustifiedCopy`・`Artifact.SingleSource`・`Artifact.singleSource_iff_of_leveled`
- よく構造化されていること：`Artifact.WellStructured`・`Artifact.DocumentsGuide`・`Artifact.documents_wellStructured`
- よく地図になっていること：`Artifact.placeAt`・`Artifact.pathOf`・`Artifact.uses`・`Place.kebab`・`Place.face`・`Artifact.WellMapped`
- 区域：`Artifact.zonePlaces`・`Artifact.SameOutside`・`Artifact.zoneSources`・`Artifact.outsideSources` など
- 変更：`Artifact.Files`・`Artifact.Diff`・`Artifact.ChangeRequest`・`Artifact.ChangeRequest.atoms`・`Artifact.ChangeRequest.Refined`・`Artifact.ChangeRequest.ChangesRules`・`Artifact.ChangeRequest.RequestWorded`・`Artifact.ChangeRequest.requestWorded_iff_of_speaksNeeds`・`Artifact.ChangeRequest.apply`・`Artifact.ChangeRequest.applySpec`・`Artifact.ChangeRequest.spec_apply`・`Artifact.ChangeRequest.keep`・`Artifact.ChangeRequest.applySpec_keep`

## 成果物について問える性質の比べ方

| 性質 | 段（[規則の強さ](../../Discipline/discipline.md)） | 何を見るか |
| --- | --- | --- |
| 正しい（`Artifact.Correct`） | 条件 | 要件が成り立ち、振る舞いが実現される |
| 適合する（`Artifact.Conforms`） | 条件 | ソースが設計ルールに従う |
| SSoT に従う（`Artifact.SingleSource`） | 逸脱＋理由 | 同じ事実が、ずれ得る二か所にない |
| 仕様がドキュメントで読める（`Artifact.SpecDocumented`） | 条件 | アクター・要求・期待される振る舞い・要件・制約・設計ルールが、どれもドキュメントにある |
| 仕様が種類ごとのドキュメントで読める（`Artifact.SpecInGenres`） | 条件 | 項目が、その種類のドキュメントの、問いに答える節にある |
| 仕様のドキュメントは下の項目を名前で参照する（`Artifact.SpecReferencesDown`） | 条件 | 参照が依存の順で下へだけ向き、写しを作らず、切れていない |
| ドキュメントは今の断面だけを書く（`Artifact.DocumentsCurrent`） | 条件 | ドキュメントが、経緯や決定の記録を持たない |
| よく構造化されている（`Artifact.WellStructured`、[ブロックの木](../../InformationArchitecture/Block/block.md)） | 程度 | ファイルの中で、見出しで止まれる |
| よく地図になっている（`Artifact.WellMapped`、[地図](../../InformationArchitecture/Map/map.md)） | 程度 | ファイルの並びで、名前で絞れ、兄弟の表だけを使う |

## 読ませるかと要約の受け持ち

| | 読ませるかを決めるもの | 要約を受け持つもの |
| --- | --- | --- |
| ソース | 宣言の形（`Source.Form.intent`）。主張（`theorem`）は主張で、定義（`def`）は docstring で止まれる | 宣言の見出し（名前と型と docstring） |
| ドキュメント（md） | 書式の決まり：見出しは読ませる（`Artifact.DocumentsGuide`） | ファイルの説明（OKF の `description`） |

## 仕様のドキュメントの種類

| 種類 | 書く項目 | 節 |
| --- | --- | --- |
| アクター | アクター | アクター |
| 期待される振る舞い | 期待される振る舞い | 因子と水準・期待値 |
| ユースケース | 要求と、そのユースケース、それから導かれた要件 | ユースケース・因子と水準・流れ・要件 |
| 制約 | 制約 | 制約 |
| 設計ルール | 設計ルール | 設計ルール・出どころ |

- 要件を、機能要件と非機能要件に分けない。ふつう非機能要件と呼ばれるもののうち、あるユースケースの質（応答の速さなど）は、そのユースケースの要件になる。どのユースケースにもかかる選べない条件は制約に、ソースの書き方の決まり（保守のしやすさなど）は設計ルールになる。
- ユースケースは、振る舞いを畳み込む使い方で、振る舞いの一つの型ではない。ユースケースのドキュメントは、流れの節で振る舞いを名前で参照し、その期待値を書き写さない。要求のユースケースは、要求と同じユースケースのドキュメントに書く。
- アクターは、要求に登場することで断面にある。
- 参照は、依存の順で下へだけ向ける。

```
アクター ──────────┐
                   ├──→ ユースケース ──┐
期待される振る舞い ┘                   ├──→ 設計ルール
制約 ──────────────────────────────────┘
```

  矢印の先のドキュメントが、元の項目を名前で参照する。ユースケースのドキュメントは、流れで振る舞いを名前で参照する。ユースケースと期待される振る舞いのドキュメントは、設計ルールを参照しない。参照先の中身は書き写さないので、どの項目も正本は一つである。

## このリポジトリでの当てはめ

- フォルダの表（`Place.face`）は、`index.md`（OKF の仕様が入口と定める）と、フォルダの `Model.lean` と説明の md（このリポジトリの決まり）である。
- 使う（`Artifact.uses`）は、成果物が持つ参照の道（`Artifact.refs`）を地図で引いて求める。参照には Lean の import と md の `sources` が入り、md のリンクは入らない。
- 要件や設計ルールを書いたドキュメントと、それを実現するソースは、抽象度が違う。二つがずれても写しのずれではなく、要件が成り立たない（正しさ）か、ルールに従っていない（適合）かの問題になる。SSoT が問題になるのは、ドキュメントがソースの抽象度まで降りて言い直したときである。
- 説明の md は Lean の正本の読み物で、Lean の定義を言い直さない（`README.md` の「知識の書き方」）。言い直すと、手で書いた写しになり、SSoT に反する。

## ほかとのつながり

- 費用（区域のソースの費用、ルールとソースの費用、区域の中でソースが最小）は、[開発者](../Developer/developer.md)が持つ。
- 区域は、Issue が触れてよい場所を渡すのに使う（`Issue.zone`、[Issue](../Issue/issue.md)）。
- 変更の Task は仕様（`Artifact.Spec`）を変え、リファクタリングは仕様を変えない（[Task](../Task/task.md)）。
- 変更要件は、Issue と PR の範囲が持つ（[Issue](../Issue/issue.md)・[PR](../PullRequest/pull-request.md)）。何も変えない変更要件は、リファクタリングの Issue の変更要件になる。
- 理由つきの写しを入れることは、PR の逸脱になる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
