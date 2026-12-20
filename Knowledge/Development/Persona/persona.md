---
type: concept
title: ペルソナ
description: 背景知識と嗜好が操作の選択にどう関わり、試行の結果から目的の達成をどう判定するか。
tags:
  - development
  - persona
sources:
  - resource: ./Model.lean
  - resource: ./Trial.lean
  - resource: ./Use.lean
  - resource: ../Observation/Model.lean
  - resource: ../Actor/Model.lean
  - resource: ../UseCase/Model.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-15T12:42:34Z"
---

# ペルソナ

## 同じ目的でも選ぶ操作が変わるのはなぜか

ペルソナは[アクター](../Actor/actor.md)に属する代表的な個体である。同じアクターに属する個体は目的の一覧を共有する。何を既に知っているかを背景知識に、何を好むかを嗜好に分けて持つので、一方を固定して他方の違いを調べられる。

## 試行から何が分かるか

試行では、目的、背景知識、嗜好と、その時点までに実装から得た状態に基づいて、次の操作を選ぶ。同じ条件でも複数の選択があり得る。最初の操作を選ぶ前でも、操作の途中でも、断念を記録できる。

目的を達成したかどうかは、選んだ操作列を実装で[観測](../Observation/observation.md)して得た状態から判定する。断念した時点で既に目的がかなっている場合もある。習得が必要なら、足りない知識を補った後の試行で達成を確かめる。習得と利用の時間を使った比較は[妥当性確認](../Validation/validation.md)で読む。

## 誰の目的を扱うか

[ユースケース](../UseCase/use-case.md)の主体は目的を持つペルソナである。操作を別のペルソナが分担しても、目的は主体に結び付いたままである。

## Lean で読むもの

- `Model.lean`：`Persona`・`Persona.goals`
- `Trial.lean`：`Persona.Action`・`Persona.Trial`・`Persona.Trial.result`・`Persona.Trial.Selects`・`Persona.Trial.Trace`・`Persona.Trial.GaveUp`・`Persona.Trial.Achieved`
- `Use.lean`：`Persona.Trial.missing`・`Persona.Trial.afterLearning`・`Persona.Trial.Use`
