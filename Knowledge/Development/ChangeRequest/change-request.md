---
type: concept
title: 変更要件
description: 仕様をどう変えるか。ファイルの変更は持たず、どの時点の成果物にも当てられる変え方として持つ。Issue と PR の範囲が持ち、何も変えない変更要件はリファクタリングの Issue の変更要件になる。
tags: [development, change-request]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 変更要件

変更要件（`Artifact.ChangeRequest`）は、[成果物](../Artifact/artifact.md)の仕様（`Artifact.Spec`）をどう変えるかである。

## Lean で読むもの

`Model.lean` に、次の順で置いている。

- 変更：`Artifact.Files`・`Artifact.Diff`・`Artifact.ChangeRequest`・`Artifact.ChangeRequest.atoms`・`Artifact.ChangeRequest.Refined`・`Artifact.ChangeRequest.RequestWorded`・`Artifact.ChangeRequest.requestWorded_iff_of_speaksNeeds`・`Artifact.ChangeRequest.apply`・`Artifact.ChangeRequest.applySpec`・`Artifact.ChangeRequest.spec_apply`・`Artifact.ChangeRequest.ChangesRules`・`Artifact.ChangeRequest.keep`・`Artifact.ChangeRequest.applySpec_keep`・`Artifact.ChangeRequest.proposed_mem_apply`

## ほかとのつながり

- 変更要件は、Issue と PR の範囲が持つ（[Issue](../Issue/issue.md)・[PR](../PullRequest/pull-request.md)）。何も変えない変更要件は、リファクタリングの Issue の変更要件になる。
