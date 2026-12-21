---
type: concept
title: 振る舞い
description: 操作の受理条件と、受理・拒否それぞれの後に残る状態を扱う。照合・ユースケース・割り方への道を案内する。
tags:
  - development
  - behavior
  - verification
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ./Enrich.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Observation/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-21T12:44:22Z"
---

# 振る舞い

## 操作について何を確かめたいか

- **いつ受理され、何が残るか。** 仕様を読む入口は `Behavior.Guard`、`Behavior.Expected`、`Behavior.Refusal`。前後の操作も含めて追うときは、[ユースケース](../UseCase/use-case.md)から読む。
- **手元の入力で期待どおりに動いたか。** 一つの状態と引数での照合は[検証](../Verification/verification.md)の `Behavior.Matches`、振る舞い全体の実現は[観測](../Observation/observation.md)の `Behavior.RealizedBy` を読む。
- **操作の変更はどこまで外に見えるか。** [成果物](../Artifact/artifact.md)の `Behavior.changes` で変更前後を比べ、[Task](../Task/task.md)の `Task.outerReach` で外の巻き込みを見積もる。

## 削除を試せることと、削除を受理すること

記事の削除なら、ガードは「削除権限がある」という受理条件になる。権限のない利用者が削除要求を送っても、ガードが偽なので受理しない。拒否を示す応答を確かめ、記事を読み直して残っていることも確かめる。表示だけ「権限がありません」に変えるなら、表示の因子だけに変化を許す。監査記録を残す仕様なら、外から読める記録も因子に加えて拒否後の水準を書く。

送信を受理した後に配送に失敗した場合は、受理後の期待値に「送信エラー」を書く。拒否と同じエラー表示になっても、受理したかどうかは応答や受付履歴で区別できるようにする。

## どこまで試せるか

画面に削除ボタンがなくても、公開 API に同じ利用者として要求を送れるなら試せる。対象の境界で状態と引数を用意して要求を渡す経路が一つもなければ、偽の組に、何を用意できないかを `refusal` の `.error` に書く。例えば端末が署名する引数に、端末が作れない組を指定した場合である。経路の有無は仕様を書く人が判断する。試せない組を拒否の成功に数えない。手段の費用や CI の都合で試さない組は[検査設計](../QualityAssurance/quality-assurance.md)に残す。

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。

## Lean で読むもの

- `Model.lean`：`Behavior.Guard`・`Behavior.Guard.Case`・`Behavior.Expected`・`Behavior.Refusal`・`Behavior`・`Behavior.Checkable`・`Behavior.Attempt`・`Behavior.accepted`・`Behavior.Exposed`・`Behavior.SameState`
- `Genre.lean`：`Behavior.Reader.Question.factors`・`Behavior.Reader.Question.guard`・`Behavior.Reader.Question.expected`・`Behavior.Move.factors`・`Behavior.Move.guard`・`Behavior.Move.expected`・`Behavior.genre`
- `Enrich.lean`：`Factor.Case.Agrees`・`Factor.Enriches`・`Behavior.On`・`Behavior.On.guard`・`Behavior.On.expected`・`Behavior.Step`・`Behavior.Leads`・`UseCase.Step.ConcretizedBy`・`UseCase.Step.RunBy`・`UseCase.Run`・`UseCase.Coherent`・`UseCase.Behaves`・`Behavior.UsedBy`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`Level`・`Factor`・`Factor.Case`・`UseCase`
- [要件](../Requirement/requirement.md)の `Genre.lean`：`Requirement.Move.requirements`
- [成果物](../Artifact/artifact.md)の `Diff.lean`：`Behavior.Change`・`Behavior.changes`
- [Task](../Task/task.md)の `Model.lean`：`Task.outerReach`
- [観測](../Observation/observation.md)の `Model.lean`：`Implementation.observe`・`Behavior.RealizedBy`
- [検証](../Verification/verification.md)の `Model.lean`：`Factor.cases`・`Behavior.attempts`・`Behavior.Matches`
