---
type: concept
title: 開発者
description: これからソースを読む人。ルールとソースを読む費用は、開発者の頭の中のモデルで決まり、読まれるたびにかかる。承認者は開発者たちのゲートキーパーで、既定路線からの逸脱に理由を求める。
tags: [development, developer, cost]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# 開発者

開発者（`Developer`）は、これからソースを読む人。ルールとソースを読む費用は、開発者が払い、ソースが読まれるたびにかかる。開発者は、[Requestor](../Requestor/requestor.md) が書いた Issue を読んで PR を書く。承認者（[PR](../PullRequest/pull-request.md)）も開発者の一人で、開発者たちのゲートキーパーとして、この変更を入れても開発者たちの読む費用が不当に増えないかを判断する。

## エントロピーとは何を測るか

エントロピーは、今のソースの費用が、同じ仕様で達成できる最小の費用を超える分である。区域ごとに測る。最小かどうか（`Artifact.MinimalSource`）を、どれだけ離れているかに広げたもので、0 のときに最小と一致する。

## 読む費用をどの判断に使うか

- ソースを読む費用は、ソースを[ブロックの木](../../InformationArchitecture/Block/block.md)としてたどる費用で、開発者の[頭の中のモデル](../../Documentation/Reader/MentalModel/mental-model.md)（どのルールを知っているか）で変わる。
- 費用はどれも程度の段にあり（`NoWorse`、[規則の強さ](../../Discipline/discipline.md)）、比べるだけで線を引かない。
- 開発者は、自動の証拠で確かめられない振る舞いと、加えた外から見える振る舞いを人として確かめ（[検証](../Verification/verification.md)の `Verification.trusted`）、逸脱の理由を書いて読む。その費用の物差しも `Developer` に置き、Issue の[割り方](../Task/task.md)の費用（`Task.checkCost`・`Task.exposedCheckCost`）を見込むのに使う。
- この費用を使うのは、承認の費用と ROI（[PR](../PullRequest/pull-request.md)）、既定路線と見積もり（[既定路線と逸脱](../Deviation/deviation.md)）、費用を下げる活動（[リファクタリング](../Refactoring/refactoring.md)）である。

## Lean で読むもの

- `Model.lean`：`Developer`・`Developer.blockCost`・`Developer.source`・`Rule.cost`・`Source.cost`・`Artifact.zoneSourceCost`・`Artifact.ruleSourceCost`・`Artifact.MinimalSource`・`Artifact.Rival`・`Artifact.leastSourceCost`・`Artifact.entropy`
