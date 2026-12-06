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

## リファクタリングする

リファクタリングの Issue に応える PR は、要件・振る舞い・ルールを変えず（`PullRequest.Keeps`）、区域のソースの費用（`Artifact.zoneSourceCost`）を作った時点より大きくしない（`PullRequest.ZoneNoWorse`）。この二つを満たして解決することを、リファクタリングする（`PullRequest.Refactors`）という。

| | 縛り | 終わったか |
| --- | --- | --- |
| 段 | 条件（`Accepts`） | 程度（`NoWorse`） |
| 中身 | 要件・振る舞い・ルールを変えない（`PullRequest.Keeps`） | 区域のソースの費用が、変更前より大きくない |

- 縛りは条件の段にあり、破れば受け入れない（`PullRequest.not_resolves_of_not_keeps`）。解決すれば、要件・振る舞い・ルールは作った時点のままである（`PullRequest.keeps_of_refactoring`）。終わったかは程度の段にあり、線を引かず比べるだけである（[規則の強さ](../../Discipline/discipline.md)）。
- ルールの変更は含めない。ルールを変えると、覚える費用もソースを読む費用も変わり、ソースの組み替えとは別の判断になるためである。

## 土台

要求の PR の既定路線（[既定路線と逸脱](../Deviation/deviation.md)）は、Issue の区域の外を作った時点のままにする（`Change.outsideSources_eq_of_default`）。ソースの費用は区域の中と外の和に分かれる（`Artifact.sourceCost_split`）ので、要求の PR が下げられるのは区域の中の費用だけで、区域の外の費用を下げられるのはリファクタリングだけである。リファクタリングは、以後の要求の PR の土台になる。

- リファクタリングの区域が要求の Issue の区域に含まれ（`Map.Zone.Sub`）、リファクタリングの PR が自分の区域の外に触れなければ、その上での要求の PR の既定路線は、リファクタリングがなかった場合と変わらない（`PullRequest.defaultMinimalSource_iff_of_sub`）。要求の PR でもできたことだからである。
- 土台になるのは、要求の Issue の区域の外の費用を下げた分である。リファクタリングが区域の外のソースの費用を下げ、要求の PR の区域の中の組み替えが、リファクタリングの後の断面にも載せ替えられるなら、リファクタリングの後の既定路線の費用は、リファクタリングがなかった場合より大きくならない（`PullRequest.default_cost_le_of_refactoring`）。
- 載せ替えられることは仮定に置く。正しさは区域の中と外のコードの協調で決まり、区域の外を組み替えると、区域の中の組み替えがそのまま正しいとは限らないためである。
