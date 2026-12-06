---
type: concept
title: このモデルと GitHub
description: このモデルと GitHub を、縦の境界で結ばれた二つのコンテキストとして書く。モデルの言葉を GitHub の言葉で実現し、GitHub が実現しきれていないところ（既定でないブランチへのマージで Closes が効かないこと）を、その上で書く。
tags: [development, github, context, boundary]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# このモデルと GitHub

このモデルと GitHub は、二つの[コンテキスト](../../DomainModeling/domain-modeling.md)である（`Context.model`・`Context.gitHub`）。このモデルが上のコンテキストで、GitHub はそれを実現する下のコンテキスト。同じ「ブランチ」でも、このモデルでは役割・分かれ元・出来事の履歴を持ち、GitHub では ref を指す。

二つの間は縦の境界で、宣言のブロックの見出し（名前と docstring）をこのモデルの言葉で、本文を GitHub の言葉で書く（ソースのブロックでは `Source.Block.Realizes`）。GitHub の側は、実現に要るところだけを置く。

| GitHub の言葉 | 中身 |
| --- | --- |
| Issue（`GitHub.Issue`） | 番号、閉じているか、sub-issue、blocked by の相手 |
| リポジトリ（`GitHub.Repo`） | 既定のブランチ、ref の名前、Issue |
| マージ（`GitHub.Merge`） | マージ先のブランチと、本文の `Closes` が指す Issue |

## 縦の境界

| このモデルの言葉（見出し） | GitHub の言葉（本文） |
| --- | --- |
| 解決された（`GitHub.Resolved`） | Issue が閉じている |
| 子が済んだ（`GitHub.ChildDone`） | 親の Issue の sub-issue が閉じている |
| Blocked（`GitHub.Blocked`） | blocked by の相手に、閉じていない Issue がある |
| ブランチ（`GitHub.Branch`） | ref の名前。役割・分かれ元・出来事の履歴は、GitHub の側にはない |

## 実現しきれていないところ

`Closes` は、既定のブランチへのマージでだけ効く（`GitHub.Repo.closedBy`）。子の PR を親のブランチへ入れても、`Closes` では子の Issue は閉じない（`GitHub.Repo.closedBy_eq_nil`）。このモデルでは子は済んだ（`Issue.DoneAt`）ので、GitHub では子の Issue を手で閉じて、子が済んだことを実現する。
