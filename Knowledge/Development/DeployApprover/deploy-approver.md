---
type: concept
title: デプロイの承認者
description: デプロイを外に出す前に止める役割。利用者に代わって、戻せない外の巻き込みを判断し、前の断面の結果を使ってよいかも取り返しのつかなさで決める。
tags: [development, deploy, approver, role]
sources:
  - resource: ./Model.lean
  - resource: ../Repository/Model.lean
generated: { by: "google/gemini-4-neon", at: "2026-12-19T09:58:25Z" }
---

# デプロイの承認者

デプロイの承認者（`Repository.Deployment.approver`）は、幹の断面を外に出すデプロイを事前に止める役割である。利用者に代わって、戻せない外の巻き込みを判断する。外に出したものは戻らない（[リポジトリ](../Repository/repository.md)の `Repository.exposed_rollback`）ため、承認がなければデプロイできず、モデルが持たない判断を引き受ける。

## 二つの承認者の分担

| 役割 | 事前に止める出来事 | 誰に代わって何を守るか |
| --- | --- | --- |
| デプロイの承認者 | 幹の断面を外に出すデプロイ | 利用者に代わって、戻せない外の巻き込みを守る |
| [PR の承認者](../PullRequestApprover/pull-request-approver.md) | ブランチへの取り込み・破棄 | [開発者](../Developer/developer.md)に代わって、逸脱の理由の妥当さと読む費用（中の巻き込み）を守る |

- 取り込みの承認とデプロイの承認は別のものである。取り込んでも外には出ないので、PR を承認しても、外に出してよいことにはならない。同じ人が二つを兼ねてよいが、同じ人であることは求めない。
- [プロジェクトマネージャー](../ProjectManager/project-manager.md)がリポジトリの決まりを事後に見張り、リリースの前の[品質保証](../QualityAssurance/quality-assurance.md)のきっかけを作るのに対し、デプロイの承認者は外に出す前にその場で止める。

## 出す範囲と品質保証の読み方

- 承認者は、出す断面・出す範囲・その範囲で加わるまたは出なくなる外から見える振る舞いと、出す断面に対する[品質保証](../QualityAssurance/quality-assurance.md)の実施を読む。振る舞いの有無はその範囲に今出ているものと比べ、範囲を絞って出す決まり（`Repository.Staged`、[リポジトリ](../Repository/repository.md)）と同じ読みをする。
- 品質保証については、実施した断面が出す断面と同じか、前の断面の結果を使った項目とその理由、前の断面の結果を使った項目が覆う振る舞いのうちその範囲で加わる・出なくなる外から見える振る舞いに入るものを読む。
- 狭い範囲で出した結果の良し悪しと同じく、前の断面の結果を使ってよいかは、モデルに基準を置かず、出す範囲も含めて承認者が取り返しのつかなさで判断する。たとえば同じ項目でも、狭い輪に出すときは認め、広い輪に広げるときは確かめ直す判断があり得る。
- 例：振る舞いを変えた断面を出すとき、手順にその名前を持つ[ユースケース](../UseCase/use-case.md)の項目で前の断面の結果を使っていれば、出なくなる古い振る舞いと加わる新しい振る舞いの両方が、前の断面の結果を使った項目が覆う外から見える振る舞いに現れる。品質保証のあとに修正が幹に届いたまま修正後の断面を出そうとすると、実施した断面が出す断面と同じでないことが表に出る。

## まだ決めていないこと

- デプロイの依頼の文書とその書き手（[PR](../PullRequest/pull-request.md) における文書の種類と書き手にあたるもの）。
- 狭い範囲で出した結果の良し悪しを承認者がどう判断するか。

## Lean で読むもの

- `Model.lean`：`Repository.Deployment.liveBehaviors`・`Repository.Deployment.added`・`Repository.Deployment.removed`・`Repository.Deployment.SameSection`・`Repository.Run.Reused`・`Repository.Run.reused`・`TestDesign.Target.CoversBehavior`・`Repository.Deployment.reusedExposed`・`Repository.Deployment.qaRun`・`Repository.Deployment.qaSameSection`・`Repository.Deployment.qaReused`・`Repository.Deployment.qaReusedExposed`・`Repository.Deployment.Approver.Question.*`・`Repository.Deployment.Approver.Part`・`Repository.Deployment.Approver.Part.topic`・`Repository.Deployment.Approver.parts`・`Repository.Deployment.Approver.purpose`・`Repository.Deployment.approver`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository.Deployment.Approval`
