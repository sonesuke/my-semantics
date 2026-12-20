---
type: concept
title: リファクタリング
description: 仕様（要件・振る舞い・設計ルール）を変えず、作業領域のソースの費用を下げる活動。変更の PR の作業領域の外の費用を下げられるのはリファクタリングだけで、以後の変更の PR の土台になる。
tags:
  - development
  - refactoring
  - cost
sources:
  - resource: ./Model.lean
  - resource: ../Issue/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# リファクタリング

リファクタリングは、[開発者](../Developer/developer.md)が払うルールとソースの費用を下げる活動である。費用を下げる仕事は、二つに分かれる。変更の PR は変更の周り（Issue の作業領域の中）を整え、リファクタリングは変更と関係ない場所まで含めて、作業領域のソースを組み替える。リファクタリングの Issue（`Task.Kind.refactoring`）は、要件を提案しない [Task](../Task/task.md) を伝える。

## 段の比べ方

|      | 縛り                                  | 終わったか                                                                      |
| ---- | ------------------------------------- | ------------------------------------------------------------------------------- |
| 段   | 条件（`Accepts`）                     | 程度（`NoWorse`）                                                               |
| 中身 | 仕様を変えない（`PullRequest.Keeps`） | 作業領域のソースの費用が、変更前より大きくない（`PullRequest.WorkAreaNoWorse`） |

## 変更の PR やルールの変更との境界

- 変更の PR の既定路線は、作業領域の外を作った時点のままにする（`Change.outsideSources_eq_of_default`、[既定路線と逸脱](../Deviation/deviation.md)）。作業領域の外の費用を下げられるのはリファクタリングだけで、リファクタリングは、以後の変更の PR の土台になる。
- ルールの変更は含めない。ルールを変えると、覚える費用もソースを読む費用も変わり（[開発者](../Developer/developer.md)）、ソースの組み替えとは別の判断になるためである。

## Lean で読むもの

- `Model.lean`：`PullRequest.WorkAreaNoWorse`・`PullRequest.Refactors`
