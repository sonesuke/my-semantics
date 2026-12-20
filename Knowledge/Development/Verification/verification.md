---
type: concept
title: 検証
description: PR の検証は、変えた振る舞いに対応する検査設計の項目のうち従来の自動と AI の実動作を確かめたか、確かめない理由を持つ。どの手段も実装を動かして仕様と照らす。ユースケースの畳み込みの照合と人による確かめは、PR ごとに繰り返す費用を避けて品質保証へ移す。意図や目的と照らすのは妥当性確認の側で、品質保証ではペルソナの試行として実施する。AI の実動作は従来の自動の証拠とは別に定め、記録が残ることと実装した者からの独立を条件とする。
tags:
  - development
  - verification
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../QualityAssurance/Model.lean
generated:
  by: anthropic/claude-opus-5-5
  at: "2026-12-20T08:01:55Z"
---

# 検証

PR ごとの確かめは、その PR が変えた振る舞い（`Artifact.Diff.ChangedBehavior`）に対応する[検査設計](../QualityAssurance/quality-assurance.md)の項目に絞る。操作を試した結果を期待値と照らすときは `Behavior.Matches`、その結果から[要件](../Requirement/requirement.md)が成り立つと言えるかを調べるときは `Requirement.ArguedFrom` を読む。変更したソースが設計ルールを守るかは[適合の検査](../Conformance/conformance.md)に進む。

## PR の検証と品質保証の分担

PR が扱うのは振る舞い一つか二つであり、プロダクト全体の確かめはリリースの前に[品質保証](../QualityAssurance/quality-assurance.md)でスイート全体を実施する。

| 対象                                                              | 確かめる場                                         | 役割・扱い                                                                  |
| ----------------------------------------------------------------- | -------------------------------------------------- | --------------------------------------------------------------------------- |
| 変えた振る舞いの自動・AI 項目（`TestDesign.Item.ForPullRequest`） | PR の検証                                          | 確かめたか、確かめない理由を持つ（逸脱＋理由の段）。理由は承認者が読む      |
| ユースケースの畳み込みの照合（`UseCase.Matches`）                 | 品質保証（`TestDesign.Item.QualityAssuranceOnly`） | PR の検証の条件から外し、対の検査設計の項目として実施する                   |
| 人による確かめ（加えた外から見える振る舞いを含む）                | 品質保証（`TestDesign.Item.QualityAssuranceOnly`） | 仕様と照らす手段だが、PR ごとに繰り返すと人の費用がかさむので品質保証へ移す |
| ペルソナの試行（`TestDesign.Item.trial`）                         | 品質保証（`TestDesign.Item.QualityAssuranceOnly`） | 仕様ではなく目的と照らす、妥当性確認の側の確かめとして実施する              |
| 制約の項目・変えていない振る舞いの項目                            | 品質保証                                           | リリース前のスイート全体の実施で覆う                                        |

- PR の検証だけでは、変えていない振る舞いと品質保証へ移した項目までは保証しない。変更前の振る舞いの実現、検査設計による仕様の網羅、品質保証項目の成立と合わせて、変更後の成果物が正しいと言える。
- 想定した操作列の実現は `UseCase.Matches` から[観測](../Observation/observation.md)の `UseCase.RealizedBy` へ進み、どちらの実装も仕様を満たすときの選び分けは[妥当性確認](../Validation/validation.md)の `Validation.Outcome.Better` から読める。

## どの手段も仕様と照らす

マージ前の確かめでは、テストコードに期待値を書き写して照らす従来の自動テスト（`AutomatedEvidence`）だけでなく、AI が実装を動かして仕様と照らす実動作（`AIEvidence`）も使う。二つは性質が違うため別の証拠として定める。人の実動作（`HumanEvidence`）を含め、三つの手段は照らす相手が同じ仕様で、組み合わせを指定した項目が満たされるかは手段によらない（`TestDesign.Item.check_matches_iff_method`）。

| 証拠                               | 確かめる場 | 証拠として使う条件                                                                                                                          |
| ---------------------------------- | ---------- | ------------------------------------------------------------------------------------------------------------------------------------------- |
| 従来の自動（`Evidence.automated`） | PR の検証  | CI のように自動で観測された証拠は書き写さずに使える                                                                                         |
| AI の実動作（`Evidence.ai`）       | PR の検証  | 四つの記録（何を動かし、何を観測し、仕様のどこと照らしてどう判定したか）が残り、実装した者から独立している（`AIEvidence.Usable`、条件の段） |
| 人の実動作（`Evidence.human`）     | 品質保証   | PR ごとに繰り返すと人の費用（[開発者](../Developer/developer.md)の `Developer.check`）がかさむので、リリース前にまとめて実施する            |

- AI の実動作の項目は、従来の自動の証拠に頼らず、条件を満たした AI の実動作の証拠だけで確かめる（`Coverage.CheckedFor`）。記録が一つでも欠けたり、実装した者と同じ主体が確かめたりした結果は、理由を書いても証拠として使えない。

## 意図や目的と照らすのは妥当性確認

作ったものが意図や目的に合うかは、仕様と照らす検証では問わない。その問いは[妥当性確認](../Validation/validation.md)の側にあり、[品質保証](../QualityAssurance/quality-assurance.md)では、ペルソナに目的だけを伝えて試させる項目（`TestDesign.Item.trial`）として実施する。人が確かめる項目でも、組み合わせを指定していれば仕様と照らす検証の手段であり、試行とは別である。

## 確かめた項目から要件と PR をたどる

- 確かめない検査項目と示さない要件の理由は `Verification.uncovered` に集まり、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 同じ証拠をいくつもの組み合わせや項目の確かめに使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。

## まだ決めていないこと

- AI の実動作の判定の正しさを確かめる方法（範囲の外）。ここでは記録が残ることと実装した者からの独立だけを条件とし、判定そのものの正しさは問わない。
- ガードの外で実装が何をするか（その操作ができないことを確かめるか）。このモデルでは確かめない。

## Lean で読むもの

- `Model.lean`：`Agent`・`AutomatedEvidence`・`AIEvidence.Record`・`AIEvidence.Record.Complete`・`AIEvidence`・`AIEvidence.Usable`・`HumanEvidence`・`Evidence`・`Evidence.method`・`Evidence.Usable`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`・`Coverage.CheckedFor`・`CoverageFor`・`Factor.cases`・`Behavior.cases`・`Requirement.ArguedFrom`・`Argued`・`Argued.justifications`・`Behavior.Matches`・`UseCase.Matches`・`Artifact.Diff.ChangedBehavior`・`TestDesign.Item.method`・`TestDesign.Item.Matches`・`TestDesign.Item.ForPullRequest`・`TestDesign.Item.QualityAssuranceOnly`・`Verification`・`Verification.itemJustifications`・`Verification.uncovered`
- [検査設計](../QualityAssurance/quality-assurance.md)の `Model.lean`：`TestDesign.Method`・`TestDesign.Item`・`TestDesign`
