---
type: concept
title: デプロイの承認者
description: 利用者に代わって戻せない外の巻き込みを判断し、前の断面の結果を使ってよいかも取り返しのつかなさで決め、観測できない要件の理由を認めるかも判断する、デプロイの関門の役割。
tags:
  - development
  - deploy
  - approver
  - role
sources:
  - resource: ./Model.lean
  - resource: ../Repository/Model.lean
  - resource: ../QualityAssurance/Requirement.lean
generated:
  by: anthropic/claude-opus-5-5
  at: "2026-12-20T08:37:53Z"
---

# デプロイの承認者

デプロイの承認者（`Repository.Deployment.approver`）は、利用者に代わって、戻せない外の巻き込みを判断する役割である。モデルが持たない判断を引き受け、外に出す関門に立つ。

## PR の承認者との分担

- デプロイの承認者が利用者に代わって外の巻き込みを守るのに対し、[PR の承認者](../PullRequestApprover/pull-request-approver.md)は[開発者](../Developer/developer.md)に代わって中の巻き込みを守る。
- 二つの承認は役割として分けており、同じ人が兼ねてよいが、同じ人であることは求めない。
- [プロジェクトマネージャー](../ProjectManager/project-manager.md)がリポジトリの決まりを事後に見張り、リリースの前の[品質保証](../QualityAssurance/quality-assurance.md)のきっかけを作るのに対し、デプロイの承認者は外に出す前にその場で判断する。

## 観測できない要件の理由を認める

品質保証で確かめられないまま出る要件は、観測できないとして理由を添えたものだけである。出す断面のそれらの要件と理由は、承認者が読む部分に入る（`Repository.Deployment.Approver.reads_unassured`）。たとえば「診断に秘密の値を書き出さない」に、秘密の値を診断に渡す経路がコードにないことを理由として添えていれば、承認者は、その要件が本当に観測できないか、その根拠で外に出してよいかを判断する。観測できるのに理由で逃げている要件なら、認めずに[検査設計](../QualityAssurance/quality-assurance.md)か仕様を直させる。

## 関連するページ

- デプロイの記録・範囲を絞って出す決まり・出す前に承認者が読む部分の具体例と未決の項目は、[リポジトリ](../Repository/repository.md)に置く。
- 出す断面に対して実施する検査の設計と記録のたどり方は、[検査設計](../QualityAssurance/quality-assurance.md)と[リポジトリ](../Repository/repository.md)で扱う。
- 役割の枠組みは[役割](../../Documentation/Role/role.md)に置く。

## Lean で読むもの

- `Model.lean`：`Repository.Deployment.liveBehaviors`・`Repository.Deployment.added`・`Repository.Deployment.removed`・`Repository.Deployment.SameSection`・`Repository.Run.Reused`・`Repository.Run.reused`・`TestDesign.Target.CoversBehavior`・`Repository.Deployment.reusedExposed`・`Repository.Deployment.qaRun`・`Repository.Deployment.qaSameSection`・`Repository.Deployment.qaReused`・`Repository.Deployment.qaReusedExposed`・`Repository.Deployment.unobservable`・`Repository.Deployment.Approver.Question.*`・`Repository.Deployment.Approver.Part`・`Repository.Deployment.Approver.Part.topic`・`Repository.Deployment.Approver.parts`・`Repository.Deployment.Approver.purpose`・`Repository.Deployment.approver`
- [リポジトリ](../Repository/repository.md)の `Model.lean`：`Repository.Deployment.Approval`
- [検査設計](../QualityAssurance/quality-assurance.md)の `Requirement.lean`：`Artifact.ObservableAssured`・`Artifact.UnobservableJustified`
