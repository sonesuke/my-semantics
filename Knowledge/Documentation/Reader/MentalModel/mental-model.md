---
type: concept
title: 頭の中のモデル
description: 読み手が節を読み取って、頭の中に作るモデル。語と概念の対応、覚えている命題や事例、説明・判断・実行の能力からなり、読み進めるにつれて変わる。
tags: [documentation, mental-model, reader]
sources:
  - resource: ./Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-11-29T00:00:00Z" }
---

# 頭の中のモデル

頭の中のモデル（`MentalModel`）は、[読者](../reader.md)が節を読み取って、頭の中に作るもの。語と概念の対応（`vocabulary`）、覚えている命題や事例（`beliefs`）、説明・判断・実行の能力（`abilities`）からなり、読み進めるにつれて変わる。誤解している状態も含む。

モデルが事柄を持つ（`MentalModel.Holds`）かどうかで、書き手の内容が読み手に伝わったかを表す（`Reader.Receives`）。モデルが[役割](../Role/role.md)の目的に十分に応答できれば、理解している。
