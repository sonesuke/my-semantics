---
type: concept
title: アクター
description: 成果物を使う人や外部システムの目的と、シナリオに登場する個々のアクターの読み方。
tags:
  - development
  - actor
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Persona/Model.lean
  - resource: ../UseCase/Model.lean
  - resource: ../Artifact/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-15T12:42:34Z"
---

# アクター

## 異なる使い方を同じ目的で比べる

アクターは成果物を使う人や外部システムの種類を表す。一つの種類が持つ目的を `Actor.goals` にまとめる。目的には達成したいことだけを記し、操作の順序や実装の終了状態は含めない。こうすると手順が異なる使い方にも同じ目的を指定できる。

## シナリオの「誰」を読む

種類ごとの個体を `Actor.Member` で表す。そのうち背景知識と嗜好を定めた代表的な個体が[ペルソナ](../Persona/persona.md)である。[ユースケース](../UseCase/use-case.md)では、目的を持つ主体と各操作の担い手をそれぞれ指定する。仕様全体に登場する種類は[成果物](../Artifact/artifact.md)の `Artifact.Spec.actors` でたどれる。

## Lean で読むもの

- `Model.lean`：`Goal`・`Actor`・`Actor.goals`・`Actor.Member`
- `Genre.lean`：`Actor.Reader.Question.who`・`Actor.Move.actor`・`Actor.genre`
- [成果物](../Artifact/artifact.md)の `SpecDocument.lean`：`Artifact.Spec.Kind.genre`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.actors`
- [ユースケース](../UseCase/use-case.md)の `Model.lean`：`UseCase`・`UseCase.Step`
