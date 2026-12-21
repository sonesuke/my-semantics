---
type: concept
title: リリースノート
description: 明細の取り込みを広げるデプロイの例で、輪ごとに別のリリースノートを作り、出なくなる形式を先に知らせる理由を示す。
tags:
  - promotion
  - release-note
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../../Development/DeployApprover/Model.lean
  - resource: ../Channel/Model.lean
  - resource: ../Claim/Model.lean
  - resource: ../../Documentation/Document/Genre/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T00:00:00Z"
---

# リリースノート

[支出を表にする例](../promotion.md)で、新しい明細形式の取り込みを先週は試験の輪だけに出し、今週は一般の輪まで広げる。同じ断面でも、試験の輪の人には何も変わらず、一般の輪の人には新しい形式が加わる。古い形式の取り込みも外したなら、一般の輪の人だけがそれを失う。そこで、一つのデプロイから、輪ごとに別のリリースノートを作る。[デプロイの承認者](../../Development/DeployApprover/deploy-approver.md)が読むのはデプロイの範囲での差分で、狭い輪の人に届けるとそのままでは合わない。

## なぜ出なくなるものを先に置くか

古い形式で毎月明細を取り込んでいた人は、出なくなるものの節を読めば、手元の明細を変換し直す必要があるかが分かる。加わる形式は、使わなくても今の表づくりは困らない。出なくなるものがないときも節は省かず、ないことを伝える。読む人が探して見つからないのか、本当にないのかを区別できるようにするためである。

## 主張をどこまで書けるか

「新しい形式で支出の表ができた」と書くなら、[主張](../Claim/claim.md)の型を通す。主張は直前のデプロイの断面を根拠にするので、そのデプロイが出る輪の人には、根拠の振る舞いも出ている。[チャネル](../Channel/channel.md)の一般の告知と違い、リリースノートは利用前の人に届かないので、いちばん広い輪で根拠がそろう必要はない。

## まだ決めていないこと

- 試行したペルソナが、届ける輪にいるかは照合しない（`Knowledge.Promotion.Channel.Matches` を使うかは未定）。
- 出なくなる前に予告するか。今は出なくなったデプロイのリリースノートで知らせる。
- 出なくなるものがある輪のそれぞれに、リリースノートが必ず作られることまでは求めない。
- デプロイの依頼の文書は、Development の側で決める。

## Lean で読むもの

- `Model.lean`：`Knowledge.Promotion.Backed`・`Knowledge.Promotion.ReleaseNote`・`Knowledge.Promotion.ReleaseNote.atRing`・`Knowledge.Promotion.ReleaseNote.added`・`Knowledge.Promotion.ReleaseNote.removed`
- `Genre.lean`：`Knowledge.Promotion.ReleaseNote.Question.changed`・`Knowledge.Promotion.ReleaseNote.Question.affects`・`Knowledge.Promotion.ReleaseNote.Part`・`Knowledge.Promotion.ReleaseNote.Part.topic`・`Knowledge.Promotion.ReleaseNote.parts`・`Knowledge.Promotion.ReleaseNote.reader`・`Knowledge.Promotion.ReleaseNote.Move.removed`・`Knowledge.Promotion.ReleaseNote.Move.added`・`Knowledge.Promotion.ReleaseNote.genre`・`Knowledge.Promotion.ReleaseNote.States`・`Knowledge.Promotion.ReleaseNote.Describes`・`Knowledge.Promotion.ReleaseNote.writer`
- [デプロイの承認者](../../Development/DeployApprover/deploy-approver.md)の `Model.lean`：`Repository.Deployment.added`・`Repository.Deployment.removed`
- [チャネル](../Channel/channel.md)の `Model.lean`：`Knowledge.Promotion.Channel`・`Knowledge.Promotion.Channel.Reaches`・`Knowledge.Promotion.Channel.Matches`
- [主張](../Claim/claim.md)の `Model.lean`：`Knowledge.Promotion.Claim`
- [文書の種類](../../Documentation/Document/Genre/genre.md)の `Model.lean`：`Genre`・`Move`
