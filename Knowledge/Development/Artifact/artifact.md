---
type: concept
title: 成果物
description: 開発者が作り保守するもの。リポジトリの断面として扱い、要件・振る舞い・ファイル（事実の置き場所）・設計ルールからなる。正しさ・適合・SSoT を問え、よく構造化されているか・よく地図になっているかを程度として問える。
tags: [development, artifact]
sources:
  - resource: ./Model.lean
  - resource: ../Actor/Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Need/Model.lean
  - resource: ../Requirement/Model.lean
  - resource: ../Constraint/Model.lean
  - resource: ../Rule/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-09T00:00:00Z" }
---

# 成果物

成果物（`Artifact`）は、開発者が作り、保守するもの。リポジトリの断面（ある時点のブランチの中身）として扱う。[要求](../Need/need.md)・[制約](../Constraint/constraint.md)・取り込まれた[要件](../Requirement/requirement.md)・振る舞い・断面の[地図](../../InformationArchitecture/Map/map.md)（葉はドキュメント・[ソース](../Source/source.md)・それ以外のファイル）・[設計ルール](../Rule/rule.md)からなる。

## Lean で読むもの

- `Model.lean`：`Place`・`Artifact`・`Artifact.Spec`・`Artifact.spec`・`Artifact.Derived`・`Rule.Basis.In`・`Artifact.RulesGrounded`・`Artifact.UseCasesBehave`・`Artifact.UseCasesCoherent`・`Artifact.BehaviorsNamed`・`Artifact.needWords`・`Artifact.SpeaksNeeds`・`Artifact.places`・`Artifact.documents`・`Artifact.sources`・`Artifact.others`・`Artifact.code`・`Fact`・`Place.Has`・`Fact.level`・`Place.level`・`Artifact.Leveled`・`Artifact.Spec.Item`・`Artifact.Spec.Item.fact`・`Artifact.UseCasesLeveled`・`Artifact.useCases`・`Artifact.actors`・`Artifact.specItems`・`Artifact.SpecDocumented`・`Fact.Historical`・`Artifact.DocumentsCurrent`・`Artifact.Spec.Item.question`・`Artifact.Spec.Reader.purpose`・`Artifact.Spec.reader`・`Artifact.Spec.Kind`・`Artifact.Spec.Item.kind`・`Artifact.Spec.Kind.genre`・`Artifact.Spec.Item.StatedIn`・`Artifact.Spec.Kind.Holds`・`Artifact.Spec.Item.PlacedIn`・`Artifact.SpecInGenres`・`Artifact.Spec.Kind.rank`・`Artifact.Spec.Item.ReferredBy`・`Artifact.Spec.Item.RefersTo`・`Artifact.SpecReferencesDown`

## 成果物について問える性質の比べ方

| 性質 | 段（[規則の強さ](../../Discipline/discipline.md)） | 何を見るか |
| --- | --- | --- |
| 正しい（`Artifact.Correct`、[正しさと適合](../Correctness/correctness.md)） | 条件 | 要件が成り立ち、振る舞いが実現される |
| 適合する（`Artifact.Conforms`、[正しさと適合](../Correctness/correctness.md)） | 条件 | ソースが設計ルールに従う |
| SSoT に従う（`Artifact.SingleSource`、[SSoT](../SingleSource/single-source.md)） | 逸脱＋理由 | 同じ事実が、ずれ得る二か所にない |
| 仕様がドキュメントで読める（`Artifact.SpecDocumented`） | 条件 | アクター・要求・期待される振る舞い・要件・制約・設計ルールが、どれもドキュメントにある |
| 仕様が種類ごとのドキュメントで読める（`Artifact.SpecInGenres`） | 条件 | 項目が、その種類のドキュメントの、問いに答える節にある |
| 仕様のドキュメントは下の項目を名前で参照する（`Artifact.SpecReferencesDown`） | 条件 | 参照が依存の順で下へだけ向き、写しを作らず、切れていない |
| 振る舞いの名前が重ならない（`Artifact.BehaviorsNamed`） | 条件 | 断面の振る舞いに、同じ名前のものが二つない |
| ドキュメントは今の断面だけを書く（`Artifact.DocumentsCurrent`） | 条件 | ドキュメントが、経緯や決定の記録を持たない |
| よく構造化されている（`Artifact.WellStructured`、[構造](../Structure/structure.md)） | 程度 | ファイルの中で、見出しで止まれる |
| よく地図になっている（`Artifact.WellMapped`、[構造](../Structure/structure.md)） | 程度 | ファイルの並びで、名前で絞れ、兄弟の表だけを使う |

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
- [アクター](../Actor/actor.md)は、要求に登場することで断面にある。ユースケースの主体は、断面のアクターのどれかの一員である。
- 参照は、依存の順で下へだけ向ける。

```
アクター ──────────┐
                   ├──→ ユースケース ──┐
期待される振る舞い ┘                   ├──→ 設計ルール
制約 ──────────────────────────────────┘
```

  矢印の先のドキュメントが、元の項目を名前で参照する。ユースケースのドキュメントは、流れで振る舞いを名前で参照する。ユースケースと期待される振る舞いのドキュメントは、設計ルールを参照しない。参照先の中身は書き写さないので、どの項目も正本は一つである。

## ほかとのつながり

- 費用（区域のソースの費用、ルールとソースの費用、区域の中でソースが最小）は、[開発者](../Developer/developer.md)が持つ。
- 区域は、Issue が触れてよい場所を渡すのに使う（[区域](../Zone/zone.md)）。
- 変更の Task は仕様（`Artifact.Spec`）を変え、リファクタリングは仕様を変えない（[Task](../Task/task.md)）。
- 仕様の変え方は、[変更要件](../ChangeRequest/change-request.md)が持つ。
- 写しと理由つきの写しは、[SSoT](../SingleSource/single-source.md)が持つ。
