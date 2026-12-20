---
type: concept
title: PR の承認者
description: 開発者に代わって、逸脱の理由が妥当か、読む費用が不当に増えないか（中の巻き込み）を判断し、取り込みを事前に止める役割。
tags:
  - development
  - pull-request
  - approver
  - role
sources:
  - resource: ./Model.lean
  - resource: ../PullRequest/Model.lean
generated:
  by: google/gemini-4-neon
  at: "2026-12-19T10:04:44Z"
---

# PR の承認者

PR の承認者（`PullRequest.approver`）は、[開発者](../Developer/developer.md)に代わって、逸脱の理由が妥当か、読む費用が不当に増えないか（中の巻き込み）を判断する役割である。モデルが持たない判断を引き受け、取り込みの関門に立つ。

## デプロイの承認者との分担

- PR の承認者が開発者に代わって中の巻き込みを守るのに対し、[デプロイの承認者](../DeployApprover/deploy-approver.md)は利用者に代わって戻せない外の巻き込みを守る。
- 二つの承認は役割として分けており、同じ人が兼ねてよいが、同じ人であることは求めない。
- [プロジェクトマネージャー](../ProjectManager/project-manager.md)がリポジトリの決まりを事後に流れ全体で見張るのに対し、PR の承認者は取り込みの前にその場で判断する。

## 関連するページ

- 文書の種類・逸脱の理由・承認の費用と ROI、および親の PR・破棄の PR の承認者との違いは、[PR](../PullRequest/pull-request.md)で扱う。
- 承認者が [Issue](../Issue/issue.md) から読む要件や判断の基準は、Issue の読者の問いとして Issue の側に置く。
- 既定路線と見積もりは[既定路線と逸脱](../Deviation/deviation.md)に、役割と読む費用の土台は[役割](../../Documentation/Role/role.md)・[読者](../../Documentation/Reader/reader.md)に置く。

## Lean で読むもの

- `Model.lean`：`PullRequest.Approver.Question.*`・`PullRequest.Approver.Part`・`PullRequest.Approver.Part.topic`・`PullRequest.Approver.parts`・`PullRequest.Approver.purpose`・`PullRequest.approver`・`PullRequest.ReadsAsApprover`・`PullRequest.approvalCost`・`PullRequest.roi`
- [PR](../PullRequest/pull-request.md)の `Model.lean`：`PullRequest.Approver.Question.requested`
