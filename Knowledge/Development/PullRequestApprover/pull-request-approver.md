---
type: concept
title: PR の承認者
description: 取り込みを事前に止める役割。開発者に代わって、逸脱の理由が妥当か、読む費用が不当に増えないか（中の巻き込み）を判断する。
tags: [development, pull-request, approver, role]
sources:
  - resource: ./Model.lean
  - resource: ../PullRequest/Model.lean
generated: { by: "google/gemini-4-neon", at: "2026-12-19T09:58:25Z" }
---

# PR の承認者

PR の承認者（`PullRequest.approver`）は、ブランチへの取り込みや破棄を事前に止める役割である。これからソースを読む[開発者](../Developer/developer.md)に代わって、逸脱の理由が妥当か、この変更を入れても読む費用が不当に増えないか（中の巻き込み）を判断する。取り込みは承認がなければ起きず、モデルが持たない判断を引き受ける。

## 二つの承認者の分担

| 役割 | 事前に止める出来事 | 誰に代わって何を守るか |
| --- | --- | --- |
| PR の承認者 | ブランチへの取り込み・破棄 | [開発者](../Developer/developer.md)に代わって、逸脱の理由の妥当さと読む費用（中の巻き込み）を守る |
| [デプロイの承認者](../DeployApprover/deploy-approver.md) | 幹の断面を外に出すデプロイ | 利用者に代わって、戻せない外の巻き込みを守る |

- 取り込みの承認とデプロイの承認は別のものである。取り込んでも外には出ないので、PR を承認しても、外に出してよいことにはならない。同じ人が二つを兼ねてよいが、同じ人であることは求めない。
- [プロジェクトマネージャー](../ProjectManager/project-manager.md)がリポジトリの決まりを事後に流れ全体で見張るのに対し、PR の承認者は一つの [PR](../PullRequest/pull-request.md) を取り込む前にその場で止める。

## 役割と文書・費用とのつながり

- 承認者は、PR の文書の読者としての[役割](../../Documentation/Role/role.md)を持ち、承認者自身も[開発者](../Developer/developer.md)の一人として、作った時点の成果物のルールを知った上で文書を読む（`PullRequest.ReadsAsApprover`）。
- 「Issueは何を求めているのか」（`PullRequest.Approver.Question.requested`）は [Issue](../Issue/issue.md) の読者とも共有する問いで、承認者は Issue の本文からも要件・判断の基準・要求の価値・作業領域を読む。
- PR の文書の種類・逸脱の理由・親の PR や破棄の PR の承認者との違いは [PR](../PullRequest/pull-request.md) に、既定路線と見積もりは[既定路線と逸脱](../Deviation/deviation.md)に置く。
- 承認の費用（`PullRequest.approvalCost`）は承認者が PR の文書を読む費用（[読者](../../Documentation/Reader/reader.md)の `Reader.totalCost`）で、ROI（`PullRequest.roi`）は承認者が一度払う費用と、開発者たちが読むたびに減る費用を比べる。

## Lean で読むもの

- `Model.lean`：`PullRequest.Approver.Question.*`・`PullRequest.Approver.Part`・`PullRequest.Approver.Part.topic`・`PullRequest.Approver.parts`・`PullRequest.Approver.purpose`・`PullRequest.approver`・`PullRequest.ReadsAsApprover`・`PullRequest.approvalCost`・`PullRequest.roi`
- [PR](../PullRequest/pull-request.md)の `Model.lean`：`PullRequest.Approver.Question.requested`
