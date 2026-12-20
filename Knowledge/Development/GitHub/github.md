---
type: concept
title: このモデルと GitHub
description: このモデルと GitHub を、縦の境界で結ばれた二つのコンテキストとして書く。モデルの言葉を GitHub の言葉で実現し、GitHub が実現しきれていないところ（既定でないブランチへのマージで Closes が効かないこと）を、その上で書く。
tags:
  - development
  - github
  - context
  - boundary
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-20T08:17:23Z"
---

# このモデルと GitHub

このモデルと GitHub は、二つの[コンテキスト](../../DomainModeling/domain-modeling.md)である。このモデルが上のコンテキストで、GitHub はそれを実現する下のコンテキスト。二つの間は縦の境界で、宣言のブロックの見出しをこのモデルの言葉で、本文を GitHub の言葉で書く（`Source.Block.Realizes`）。

## 言葉の対応

| このモデルの言葉（見出し）                                        | GitHub の言葉（本文）                                           |
| ----------------------------------------------------------------- | --------------------------------------------------------------- |
| [Task](../Task/task.md) の計画を伝える [Issue](../Issue/issue.md) | GitHub の Issue の本文                                          |
| 子の Task の分け方                                                | sub-issue の親子関係                                            |
| 子が済んだ（[Issue](../Issue/issue.md)）                          | 親の Issue の sub-issue が閉じている                            |
| 解決された（[リポジトリ](../Repository/repository.md)）           | Issue が閉じていて、sub-issue なら親の Issue も解決されている   |
| Blocked（[Issue](../Issue/issue.md)）                             | blocked by の相手に、閉じていない Issue がある                  |
| ブランチ（[リポジトリ](../Repository/repository.md)）             | ref の名前。役割・分かれ元・出来事の履歴は、GitHub の側にはない |

## 実現しきれていないところ

子の PR を親のブランチへ入れても、`Closes` では子の Issue は閉じない（`GitHub.Repo.closedBy_eq_nil`）。このモデルでは子は済んだ（`Issue.DoneAt`）ので、GitHub では子の PR が親のブランチに取り込まれた時点で子の Issue を手で閉じて、子が済んだことを実現する。main への到達は待たない（[リポジトリ](../Repository/repository.md)の「親のブランチに入った子が閉じ、解決されるまで」）。

そのため、GitHub で閉じていることは、済んだことであって、解決されたこと（main に届いたこと）ではない。閉じた子は、親の Issue が閉じるまで解決されていない（`GitHub.not_resolved_of_open_parents`）。

## Issue のコメント

GitHub の Issue には、コメント欄がある。Issue を詰めていくやり取り（問い、答え、案、決めたこと。[Issue](../Issue/issue.md) の「詰め方」）は、コメントに残る。

|          | 本文             | コメント                     |
| -------- | ---------------- | ---------------------------- |
| 中身     | 今の時点の Issue | 詰めていくやり取り           |
| 変わり方 | 書き換えられる   | 積み重なる                   |
| 誰のため | 今読む人         | なぜそうなったかを辿りたい人 |

- 決まったことは、本文に書き戻す。コメントは、やり取りの記録で、結論の置き場所ではない。
- 本文だけで、読者の問いに答えられるようにする。コメントを全部読まないと、何が求められているかが分からない Issue は、結論が本文に戻っていない。

## まだ決めていないこと

- Issue が閉じた理由。ここで置く GitHub の Issue（`GitHub.Issue`）は閉じた理由を持たないので、`Closes` 以外で閉じた根の Issue も、解決された（`GitHub.Resolved`）に数える。

## Lean で読むもの

- `Model.lean`：`Context.model`・`Context.gitHub`・`Source.Block.Realizes`・`GitHub.Issue`・`GitHub.Repo`・`GitHub.Merge`・`GitHub.Repo.Closed`・`GitHub.Repo.SubIssue`・`GitHub.Repo.closedBy`・`GitHub.Repo.RepresentsChildren`・`GitHub.Resolved`・`GitHub.ChildDone`・`GitHub.Blocked`・`GitHub.Branch`
