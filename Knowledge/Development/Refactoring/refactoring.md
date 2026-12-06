---
type: concept
title: リファクタリング
description: 要件・振る舞い・ルールを変えず、区域のソースの費用を下げる活動。要求の PR の区域の外の費用を下げられるのはリファクタリングだけで、以後の要求の PR の土台になる。
tags: [development, refactoring, cost]
sources:
  - resource: ./Model.lean
  - resource: ../Issue/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-06T00:00:00Z" }
---

# リファクタリング

リファクタリングは、[開発者](../Developer/developer.md)が払うルールとソースの費用を下げる活動である。費用を下げる仕事は、二つに分かれる。要求の PR は変更の周り（Issue の区域の中）を整え、リファクタリングは変更と関係ない場所まで含めて、区域のソースを組み替える。リファクタリングの Issue（`Issue.Kind.refactoring`）は Issue の種類なので、[Issue](../Issue/issue.md) で述べる。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- リファクタリングする：`PullRequest.ZoneNoWorse`・`PullRequest.Refactors`・`PullRequest.Refactors.keeps`・`PullRequest.not_resolves_of_not_keeps`
- 土台：`PullRequest.keeps_of_refactoring`・`PullRequest.defaultMinimalSource_iff_of_sameOutside`・`PullRequest.defaultMinimalSource_iff_of_sub`・`PullRequest.default_cost_le_of_refactoring`

## 段の比べ方

| | 縛り | 終わったか |
| --- | --- | --- |
| 段 | 条件（`Accepts`） | 程度（`NoWorse`） |
| 中身 | 要件・振る舞い・ルールを変えない（`PullRequest.Keeps`） | 区域のソースの費用が、変更前より大きくない（`PullRequest.ZoneNoWorse`） |

## ほかとのつながり

- 要求の PR の既定路線は、区域の外を作った時点のままにする（`Change.outsideSources_eq_of_default`、[既定路線と逸脱](../Deviation/deviation.md)）。区域の外の費用を下げられるのはリファクタリングだけで、リファクタリングは、以後の要求の PR の土台になる。
- ルールの変更は含めない。ルールを変えると、覚える費用もソースを読む費用も変わり（[開発者](../Developer/developer.md)）、ソースの組み替えとは別の判断になるためである。
