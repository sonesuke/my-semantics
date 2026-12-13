---
type: concept
title: 成果物
description: 開発者が作り保守するもの。リポジトリの断面として扱い、要件・振る舞い・ファイル（事実の置き場所）・ルールからなる。正しさ・適合・SSoT を問え、よく構造化されているか・よく地図になっているかを程度として問える。
tags: [development, artifact]
sources:
  - resource: ./Model.lean
  - resource: ./Diff.lean
  - resource: ../Actor/Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Requirement/Model.lean
  - resource: ../Constraint/Model.lean
  - resource: ../Rule/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 成果物

成果物（`Artifact`）は、開発者が作り、保守するもの。リポジトリの断面（ある時点のブランチの中身）として扱う。[ユースケース](../UseCase/use-case.md)・[制約](../Constraint/constraint.md)・取り込まれた[要件](../Requirement/requirement.md)・振る舞い・断面の[地図](../../InformationArchitecture/Map/map.md)（葉はドキュメント・[ソース](../Source/source.md)・それ以外のファイル）・[設計ルール](../Rule/rule.md)からなる。

## Lean で読むもの

- `Model.lean`：`Place`・`Artifact`・`Artifact.Spec`・`Artifact.spec`・`Requirement.Basis.In`・`Artifact.Derived`・`Artifact.RulesGrounded`・`Artifact.RulesJudged`・`Artifact.ConstraintsRuled`・`Constraint.FulfilledIn`・`Artifact.StateOn`・`Artifact.OneState`・`Artifact.UseCasesEnriched`・`Artifact.UseCasesBehave`・`Artifact.BehaviorsUsed`・`Artifact.UseCasesCoherent`・`Artifact.useCaseWords`・`Artifact.SpeaksUseCases`・`Artifact.places`・`Rule.ExpressedIn`・`Artifact.OperationsExpressed`・`Artifact.documents`・`Artifact.sources`・`Artifact.others`・`Artifact.code`・`Fact`・`Place.Has`・`Fact.level`・`Place.level`・`Artifact.Leveled`・`Artifact.Spec.Item`・`Artifact.Spec.Item.fact`・`Artifact.actors`・`Requirement.Basis.item`・`Artifact.specItems`・`Artifact.SpecDocumented`・`Fact.Historical`・`Artifact.DocumentsCurrent`・`Artifact.Spec.Item.question`・`Artifact.Spec.Reader.purpose`・`Artifact.Spec.reader`・`Artifact.Spec.Kind`・`Artifact.Spec.Item.kind`・`Artifact.Spec.Kind.genre`・`Artifact.Spec.Item.StatedIn`・`Artifact.Spec.Kind.Holds`・`Artifact.Spec.Item.PlacedIn`・`Artifact.SpecInGenres`・`Artifact.Spec.Kind.rank`・`Artifact.Spec.Item.ReferredBy`・`Artifact.Spec.Item.RefersTo`・`Artifact.SpecReferencesDown`
- `Diff.lean`：`Artifact.Files`・`Artifact.Diff`・`Behavior.Change`・`Behavior.Change.name`・`Behavior.Change.Exposed`・`Behavior.changes`

## 成果物について問える性質の比べ方

| 性質 | 段（[規則の強さ](../../Discipline/discipline.md)） | 何を見るか |
| --- | --- | --- |
| 正しい（`Artifact.Correct`、[正しさと適合](../Correctness/correctness.md)） | 条件 | 要件が成り立ち、振る舞いが実現される |
| 適合する（`Artifact.Conforms`、[正しさと適合](../Correctness/correctness.md)） | 条件 | ソースが設計ルールを守るか、守らない理由をソースに書いている |
| SSoT に従う（`Artifact.SingleSource`、[SSoT](../SingleSource/single-source.md)） | 逸脱＋理由 | 同じ事実が、ずれ得る二か所にない |
| 仕様がドキュメントで読める（`Artifact.SpecDocumented`） | 条件 | アクター・ユースケース・期待される振る舞い・要件・制約・ルールが、どれもドキュメントにある |
| 仕様が種類ごとのドキュメントで読める（`Artifact.SpecInGenres`） | 条件 | 項目が、その種類のドキュメントの、問いに答える節にある |
| 仕様のドキュメントは下の項目を名前で参照する（`Artifact.SpecReferencesDown`） | 条件 | 参照が依存の順で下へだけ向き、写しを作らず、切れていない |
| ドキュメントは今の断面だけを書く（`Artifact.DocumentsCurrent`） | 条件 | ドキュメントが、経緯や決定の記録を持たない |
| よく構造化されている（`Artifact.WellStructured`、[構造](../Structure/structure.md)） | 程度 | ファイルの中で、見出しで止まれる |
| よく地図になっている（`Artifact.WellMapped`、[構造](../Structure/structure.md)） | 程度 | ファイルの並びで、名前で絞れ、兄弟の表だけを使う |

## 仕様のドキュメントの種類

| 種類 | 書く項目 | 節 |
| --- | --- | --- |
| アクター | アクター | アクター |
| 期待される振る舞い | 期待される振る舞いと、そこから来る要件 | 因子と水準・ガード・期待値・要件 |
| ユースケース | ユースケース | シナリオ |
| 制約 | 制約と、その出所と、そこから来る要件 | 制約・出所・要件 |
| ルール | ルール（設計ルールと運用ルール） | ルール・出どころ・判断 |

- 要件を、機能要件と非機能要件に分けない。ふつう非機能要件と呼ばれるもののうち、ある振る舞いの質（応答の速さなど）は、その振る舞いから来る要件になる。どの振る舞いにもかかる選べない条件は制約になり、そこから来る要件は制約のドキュメントに書く。ソースの書き方の決まり（保守のしやすさなど）は設計ルールになる。
- ユースケースは、振る舞いを畳み込む使い方で、振る舞いの一つの型ではない。ユースケースのドキュメントは、シナリオの節で振る舞いを名前で参照し、その期待値を書き写さない。
- [アクター](../Actor/actor.md)は、ユースケースに登場することで断面にある。ユースケースの主体は、断面のアクターのどれかの値である。
- 参照は、依存の順で下へだけ向ける。

```
アクター ──────────┐
                   ├──→ ユースケース ──┐
期待される振る舞い ┘                   ├──→ ルール
制約 ──────────────────────────────────┘
```

  矢印の先のドキュメントが、元の項目を名前で参照する。ユースケースのドキュメントは、シナリオで振る舞いを名前で参照する。ユースケースと期待される振る舞いのドキュメントは、ルールを参照しない。参照先の中身は書き写さないので、どの項目も正本は一つである。

## ほかとのつながり

- 費用（作業領域のソースの費用、ルールとソースの費用、作業領域の中でソースが最小）は、[開発者](../Developer/developer.md)が持つ。
- 作業領域は、Task が触れてよい場所を渡すのに使う（[Task](../Task/task.md)）。
- 変更の Task は仕様（`Artifact.Spec`）を変え、リファクタリングは仕様を変えない（[Task](../Task/task.md)）。
- 仕様の変え方は、[Task](../Task/task.md) の変更要件が持つ。
- 写しと理由つきの写しは、[SSoT](../SingleSource/single-source.md)が持つ。
