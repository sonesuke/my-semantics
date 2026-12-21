---
type: concept
title: 検証
description: 検査の手段は、範囲（e2e・unit）と実行者（CI・AI・人）の組で、どれも実装を動かして仕様と照らす。PR の検証は、変えた振る舞いの項目のうち CI と AI が実行するものを確かめたか、確かめない理由を持つ。人が実行する項目、ユースケースの畳み込みの照合、ペルソナの試行、制約の項目は品質保証で実施する。意図や目的と照らすのは妥当性確認の側で、品質保証ではペルソナの試行として実施する。AI の実動作は CI の自動テストの結果とは別に定め、記録が残ることと実装した者からの独立を条件とする。
tags:
  - development
  - verification
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Observation/Model.lean
  - resource: ../Artifact/Diff.lean
  - resource: ../DeployApprover/Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../QualityAssurance/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-21T12:44:22Z"
---

# 検証

PR ごとの確かめは、その PR が変えた振る舞い（`Artifact.Diff.ChangedBehavior`）に対応する[検査設計](../QualityAssurance/quality-assurance.md)の項目に絞る。操作を試した結果を期待値と照らすときは `Behavior.Matches`、その結果から[要件](../Requirement/requirement.md)が成り立つと言えるかを調べるときは `Requirement.ArguedFrom` を読む。要件の論証は、要件の出どころの振る舞いと制約に拠る。制約の項目は品質保証で実施するので、制約から来る要件の論証は品質保証の結果を待つ。品質保証で要件が確かめられるかは、[検査設計](../QualityAssurance/quality-assurance.md)の「要件ごとの表を持たない」に進む。変更したソースが設計ルールを守るかは[適合の検査](../Conformance/conformance.md)に進む。

## PR の検証と品質保証の分担

PR が扱うのは振る舞い一つか二つであり、プロダクト全体の確かめはリリースの前に[品質保証](../QualityAssurance/quality-assurance.md)でスイート全体を実施する。どちらで確かめるかは、対象の種類と、手段の実行者で分かれる。

| 項目                                                             | PR の検証                                                                                                      | 品質保証のスイート全体                                         |
| ---------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------- |
| 振る舞いの、CI と AI が実行する項目                              | 変えた振る舞いの項目（`TestDesign.Item.ForPullRequest`）を確かめたか、確かめない理由を持つ。理由は承認者が読む | 変えていない振る舞いの項目を含め、すべて実施する               |
| 振る舞いの、人が実行する項目（加えた外から見える振る舞いを含む） | 扱わない。実行者の繰り返しの費用（`TestDesign.Runner.cost`）で外す                                             | 実施する（`TestDesign.Item.QualityAssuranceOnly`）             |
| ユースケースの畳み込みの照合（`UseCase.Matches`）                | 扱わない                                                                                                       | 対の検査設計の項目として実施する                               |
| ペルソナの試行（`TestDesign.Item.trial`）                        | 扱わない                                                                                                       | 仕様ではなく目的と照らす、妥当性確認の側の確かめとして実施する |
| 制約の項目                                                       | 扱わない                                                                                                       | 実施する                                                       |

- PR の検証だけでは、変えていない振る舞いと品質保証だけで実施する項目までは保証しない。変更前の振る舞いの実現、検査設計による仕様の網羅、品質保証の項目の成立と合わせて、変更後の成果物が正しいと言える。
- 想定した操作列の実現は `UseCase.Matches` から[観測](../Observation/observation.md)の `UseCase.RealizedBy` へ進み、どちらの実装も仕様を満たすときの選び分けは[妥当性確認](../Validation/validation.md)の `Validation.Outcome.Better` から読める。

## ガードが偽のときも照合する

[振る舞い](../Behavior/behavior.md)の削除の例で、権限のある組だけを並べる `Behavior.cases` は作業の費用見積もりに残る。検査では `Behavior.attempts` を使う。無権限でも試せる要求を一つ通すだけで、記事が残っていても実現は成り立たない。拒否を返しながら記事を消す実装は、拒否後の状態で見つかる。

[ユースケース](../UseCase/use-case.md)の終状態だけを比べると、途中の不正な受理を後の操作が隠し得る。そこで各段でも観測した状態と引数で照合する。仕様と噛み合う列は従来どおりガードが真の段だけを進む。拒否を試すためにその列へ無権限の削除を足す必要はない。

## 拒否の変更を誰が読むか

- 拒否後の表示だけを仕様で変えても、同じ名前の別の振る舞いになる。[成果物](../Artifact/artifact.md)の差分では変更に数える。[デプロイの承認者](../DeployApprover/deploy-approver.md)には、対象範囲で外から見える旧版が本番から消え、新版が初めて出るなら、旧版が「出なくなる」、新版が「加わる」に現れる。
- 仕様を据え置いて実装だけを変えたときも、同じ状態で拒否から受理に変われば、PR でその振る舞いを確かめ直す。

## 手段は範囲と実行者の組で、どれも仕様と照らす

手段（`TestDesign.Method`）は、何を相手にするか（範囲）と誰が実行するか（実行者）の組である。範囲で証拠の強さが、実行者で繰り返しの費用が決まり、手段の順位は強さを先に、費用を後に比べる（[検査設計](../QualityAssurance/quality-assurance.md)の `TestDesign.Method.NoLower`）。どの手段も照らす相手は同じ仕様で、組み合わせを指定した項目が満たされるかは手段によらない（`TestDesign.Item.check_matches_iff_method`）。

| 実行者 | e2e の証拠                                    | unit の証拠                       | 証拠として使う条件                                                                                                                          |
| ------ | --------------------------------------------- | --------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------- |
| CI     | 実装の全体を動かす自動テスト（`Evidence.ci`） | 部品の自動テスト（`Evidence.ci`） | 自動で観測された証拠は書き写さずに使える                                                                                                    |
| AI     | AI の実動作（`Evidence.ai`）                  | なし（unit の実行者は CI に限る） | 四つの記録（何を動かし、何を観測し、仕様のどこと照らしてどう判定したか）が残り、実装した者から独立している（`AIEvidence.Usable`、条件の段） |
| 人     | 人の実動作（`Evidence.human`）                | なし（unit の実行者は CI に限る） | 条件はない。人が払う費用の量は[開発者](../Developer/developer.md)の `Developer.check` で測る                                                |

- AI の実動作の項目は、CI の証拠に頼らず、条件を満たした AI の実動作の証拠だけで確かめる（`Coverage.CheckedFor`）。記録が一つでも欠けたり、実装した者と同じ主体が確かめたりした結果は、理由を書いても証拠として使えない。
- unit の証拠から振る舞いまでのつなぎは、[検査設計](../QualityAssurance/quality-assurance.md)の `TestDesign.Ranked` を読む。

## 意図や目的と照らすのは妥当性確認

作ったものが意図や目的に合うかは、仕様と照らす検証では問わない。その問いは[妥当性確認](../Validation/validation.md)の側にあり、[品質保証](../QualityAssurance/quality-assurance.md)では、ペルソナに目的だけを伝えて試させる項目（`TestDesign.Item.trial`）として実施する。人が実行する項目でも、組み合わせを指定していれば仕様と照らす検証の手段であり、試行とは別である。試行も、ペルソナ（人）が実装の全体を使うので、範囲と実行者は人の e2e に数える（`TestDesign.Item.method`）。

## 確かめた項目から要件と PR をたどる

- 確かめない検査項目と示さない要件の理由は `Verification.uncovered` に集まり、PR の逸脱として承認の費用に加わる（[PR](../PullRequest/pull-request.md) の「既定路線と逸脱」）。
- 同じ証拠をいくつもの組み合わせや項目の確かめに使ってよい（[Issue](../Issue/issue.md) の「二つの検証」）。

## まだ決めていないこと

- AI の実動作の判定の正しさを確かめる方法（範囲の外）。ここでは記録が残ることと実装した者からの独立だけを条件とし、判定そのものの正しさは問わない。

## Lean で読むもの

- `Model.lean`：`Agent`・`AutomatedEvidence`・`AIEvidence.Record`・`AIEvidence.Record.Complete`・`AIEvidence`・`AIEvidence.Usable`・`HumanEvidence`・`Evidence`・`Evidence.method`・`Evidence.Usable`・`Evidence.Observed`・`Evidence.Exercises`・`Coverage.Checked`・`Coverage`・`Coverage.justifications`・`Coverage.CheckedFor`・`CoverageFor`・`Factor.cases`・`Factor.pairs`・`Behavior.cases`・`Behavior.attempts`・`Requirement.Basis.HoldsIn`・`Requirement.ArguedFrom`・`Argued`・`Argued.justifications`・`Behavior.Matches`・`Behavior.Step.Matches`・`Behavior.StepsMatch`・`UseCase.Matches`・`Artifact.Diff.ChangedBehavior`・`TestDesign.Item.method`・`TestDesign.Item.Matches`・`TestDesign.Item.ForPullRequest`・`TestDesign.Item.QualityAssuranceOnly`・`Verification`・`Verification.itemJustifications`・`Verification.uncovered`
- [検査設計](../QualityAssurance/quality-assurance.md)の `Model.lean`：`TestDesign.Scope`・`TestDesign.Runner`・`TestDesign.Runner.cost`・`TestDesign.Method`・`TestDesign.Method.NoLower`・`TestDesign.Item`・`TestDesign`
- [観測](../Observation/observation.md)の `Model.lean`：`Implementation.outcome`・`Behavior.prediction`・`Behavior.RealizedBy`
- [成果物](../Artifact/artifact.md)の `Diff.lean`：`Behavior.changes`
- [デプロイの承認者](../DeployApprover/deploy-approver.md)の `Model.lean`：`Repository.Deployment.added`・`Repository.Deployment.removed`
