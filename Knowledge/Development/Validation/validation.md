---
type: concept
title: 妥当性確認
description: 同じ目的で実装を比べ、背景知識や利用回数で優劣が逆転する理由を追う。
tags:
  - development
  - validation
  - cost
sources:
  - resource: ./Comparison.lean
  - resource: ./Cost.lean
  - resource: ../Persona/Use.lean
generated:
  by: openai/gpt-6.3-astra
  at: "2026-12-15T12:43:07Z"
---

# 妥当性確認

## 想定した手順で目的を達成できるか

[検証](../Verification/verification.md)では、想定した操作列を実行した結果が期待に合うかを確かめる。試行の[ペルソナ](../Persona/persona.md)と目的がそれぞれユースケースの主体と目的に一致し、初期状態が開始条件に合うとする。実際に選んだ操作列が引数と順番も含めて想定と一致すれば、[観測](../Observation/observation.md)による実現の証拠をその試行に適用できる。

期待に合うすべての状態が目的を満たすなら、この一致から目的の達成まで導ける。反対に、期待に合うどの状態も目的を満たさないなら、同じ条件のもとで想定した手順を実装が実現している限り、目的を達成した操作列は、想定した手順をどのように具体化して得た操作列とも異なる。

## どの結果を比べるか

同じペルソナが同じ目的で二つの実装を使った記録を比べる。想定した手順がなくても、実際に得た状態から達成を判定できる。達成は未達より優れ、未達同士は同列とする。両方で達成できたときに限り、同じ利用回数で総費用が小さい方を選ぶ。

## いつ優劣が逆転するか

総費用は一度の習得時間と、利用回数に一回の利用時間を掛けた値の和である。利用時間には迷いややり直しを含め、習得後から利用開始までの空き時間は除く。

一回の利用が短い実装は、短縮時間の累計が習得に余分にかかる時間を超えると優れる。毎回の利用時間が一定なら、初回に劣っても十分な回数で逆転する。必要な知識を既に持つ場合は習得時間がゼロになり、一回の利用が短ければ初回から優れる。

## Lean で読むもの

- [ペルソナ](../Persona/persona.md)の `Use.lean`：`Persona.Trial.Use`
- `Cost.lean`：`Validation.Cost`・`Persona.Trial.Use.cost`・`Validation.Cost.total`
- `Comparison.lean`：`UseCase.Followed`・`Validation.Outcome`・`Validation.Outcome.NoWorse`・`Validation.Outcome.Better`
