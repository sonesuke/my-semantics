---
type: concept
title: リポジトリ報告者
description: 作業の記録とリポジトリの記録から導ける数字だけを、オーナーが任免を決めるための報告にする役割。自分で判断せず、決まりを持たず、スループットを承認の条件にしない。
tags:
  - development
  - repository
  - reporter
  - role
  - measurement
sources:
  - resource: ./Model.lean
  - resource: ../Repository/Performance.lean
  - resource: ../Activity/Model.lean
  - resource: ../Task/SplitCost.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-21T00:00:00Z"
---

# リポジトリ報告者

リポジトリ報告者は、[リポジトリ](../Repository/repository.md)の性能の測るものを、オーナーが読める報告にする書き手である。読者はリポジトリのオーナー一人で（`RepositoryReporter.owner`）、報告を読んで、どのモデルをどの役割でどの時間帯に任せるかを決める。成果物（ソフトウェア）の性能と読み分けるため、PerformanceReporter とはしない。

## 承認者との対照

|            | 承認者（[PR](../PullRequestApprover/pull-request-approver.md)・[デプロイ](../DeployApprover/deploy-approver.md)） | リポジトリ報告者                         |
| ---------- | ----------------------------------------------------------------------------------------------------------------- | ---------------------------------------- |
| 文書の側   | 読者                                                                                                              | 書き手                                   |
| 判断       | 自分で判断する                                                                                                    | 判断しない。記録から導けることだけを書く |
| 決まり     | 取り込みやデプロイの関門に立つ                                                                                    | 持たない（`Accepts` を使わない）         |
| 決めること | 承認するか                                                                                                        | なし。任免を決めるのはオーナー           |

報告者が解釈を足すと、報告ごとに数字が変わり、単一出典が崩れる（`Artifact.SingleSource`）。そのため、内容が報告の数字を表すこと（`RepositoryReporter.Describes`）は、数字にない事柄を内容に入れられない形にしている。報告はリポジトリの決まりにも承認の条件にもしない。速さを理由に確かめを削らないためである。

## 読む順

1. [作業の記録](../Activity/activity.md)：仕事の一片と出来事を、リポジトリの外に持つ。
2. [リポジトリ](../Repository/repository.md)の性能の節：記録から測るもの（リードタイム・待ち・差し戻し・ボトルネック・くくり）。
3. このページ：測るものを、オーナーの問いに答える報告の節に並べる。報告の文書の種類は、[文書の種類](../../Documentation/Document/Genre/genre.md)の実例である。

報告の数字が記録から導けるのは、流れが記録に結べている（`RepositoryReporter.Grounded`）ときである。たとえば、同じ Issue の流れが二つあっても、取り込まれた時刻と main に届いた時刻はリポジトリの状態から一つに決まり、報告者が選ぶ余地はない。

## 速さと並べて添えるもの

速さ（三つの時間）だけでは、モデルも役割も選べない。表のセル（`RepositoryReporter.Cell`）は、次のものを三つの時間と並べて持つ。セルの型が持つので、添えない表は報告の数字として作れない。

| 添えるもの     | 添えないと                               | 読み方                                                                                                                                                                            |
| -------------- | ---------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 試行の数       | 試行が一つのモデルがたまたま速く見える   | どのセルも一つ以上（`RepositoryReporter.trials_pos`）                                                                                                                             |
| 重さ           | 軽い仕事ばかり当たったモデルが速く見える | [割り方](../Task/task.md)の子の費用の見込み（`RepositoryReporter.Weighed`、`RepositoryReporter.Grounded.weight`）。違えばそのまま比べない（`RepositoryReporter.Cell.Comparable`） |
| 任免の区切り   | 任免を変える前と後が一つのセルに混ざる   | 同じセルの仕事の間に、その役割の任免を変えた時点はない（`RepositoryReporter.inCell_no_appointment`）                                                                              |
| 差し戻しの回数 | 速いが差し戻されるモデルを選ぶ           | 速さと並べて、いつも読む                                                                                                                                                          |

任免を変えた時点そのものも、報告の節として作業の記録から写す。差し戻しの回数を速さと並べるのは、[リポジトリ](../Repository/repository.md)のとおり取り返しのつかなさが人が払う費用より優先し、速さを理由に確かめを削らないためである。

人がいたかは、線を引かずに、問いから返事までの時間をそのまま並べる（`RepositoryReporter.replies_raw`）。「何分以内ならいた」という線は、報告の数字の入力にない。

## まだ決めていないこと

- Issue が開いた時刻は、作業の記録が出来事として持たず、開いていた期間と開いている Issue の対応（`Performance.Tracks`）を通してしか記録に結ばれない。同じ番号の期間が二つあるときに一つに決まるかは、まだ示していない。
- 終わりの時刻の結び（`Performance.Flow.Ends`）は、済んだ状態が以後ずっと続くことを求め、済んだブランチはどれでもよい。報告者はこれをそのまま前提にしている。
- 重さを見込む、割る時点の断面は、作業の記録もリポジトリの記録も持たないので、前提として与えている（`RepositoryReporter.Weighed`）。
- 報告をどう集計して出すかの仕組みは持たない。

## Lean で読むもの

- `Model.lean`：`RepositoryReporter.Question.*`・`RepositoryReporter.questions`・`RepositoryReporter.Part`・`RepositoryReporter.parts`・`RepositoryReporter.Part.answers`・`RepositoryReporter.purpose`・`RepositoryReporter.owner`・`RepositoryReporter.ReadsAsOwner`・`RepositoryReporter.Part.name`・`RepositoryReporter.Part.move`・`RepositoryReporter.genre`・`RepositoryReporter.document`・`RepositoryReporter.era`・`RepositoryReporter.Key`・`RepositoryReporter.key`・`RepositoryReporter.inCell`・`RepositoryReporter.workWeight`・`RepositoryReporter.Cell`・`RepositoryReporter.cell`・`RepositoryReporter.Cell.Comparable`・`RepositoryReporter.Weighed`・`RepositoryReporter.Figures`・`RepositoryReporter.figures`・`RepositoryReporter.Grounded`・`RepositoryReporter.States`・`RepositoryReporter.Describes`・`RepositoryReporter.writer`
- [リポジトリ](../Repository/repository.md)の `Performance.lean`：`Performance.Flow.Agrees`・`Performance.Flow.Ends`・`Performance.Tracks`
- [作業の記録](../Activity/activity.md)の `Model.lean`：`Activity.Log`・`Activity.Appointment`
- [割り方](../Task/task.md)の `SplitCost.lean`：`Task.Plan.childCost`・`Task.Plan.splitCost`
