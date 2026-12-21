---
type: concept
title: 観測
description: 実装全体を動かして観測した結果と、仕様の期待値との照合。振る舞いとユースケースが実装で実現されているかを、成果物に頼らずに問う。
tags:
  - development
  - observation
sources:
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../UseCase/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-21T12:44:22Z"
---

# 観測

[期待される振る舞い](../Behavior/behavior.md)と[ユースケース](../UseCase/use-case.md)は仕様の側にあり、期待値を持つ。観測は実装の側にあり、受理・拒否と操作後の状態として現れる。二つを照合して、実装が仕様を実現しているかを問う。

## どの実装を観測し、結果をどこで使うか

- 照合する実装全体は、[ソース](../Source/source.md)のコードの並びである。成果物の実装全体（`Artifact.code`）は、[成果物](../Artifact/artifact.md)が持つ。
- 振る舞いの実現は、成果物が正しいか（[成果物](../Artifact/artifact.md)の `Correctness.lean`）の半分になる。
- 振る舞いを単体で確かめた結果から、ユースケースの実現を論証で導ける。確かめ方は[検証](../Verification/verification.md)が持つ。

## 同じ状態に着いたとき

削除を受理して何もしない実装と、権限がないので拒否する実装は、記事を読み直すだけでは見分けられない。応答も含めた `Implementation.outcome` を[振る舞い](../Behavior/behavior.md)と照らす。操作列をたどるときには、次の操作に渡す状態を `Implementation.observe` で取り出す。

## Lean で読むもの

- `Model.lean`：`Behavior.Outcome`・`Implementation.outcome`・`Implementation.observe`・`Behavior.prediction`・`Behavior.RealizedBy`・`Behavior.Step.observe`・`UseCase.RealizedBy`
