---
type: concept
title: 不可逆性
description: 変化を、間違えたときに戻せるかで見る。作業一つが外から見える振る舞いをどれだけ変えるか（外の巻き込み）を、作業を始める時点の断面から見込む。
tags: [development, irreversibility, risk]
sources:
  - resource: ./Exposed.lean
  - resource: ./Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Split/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 不可逆性

変化に対するリスクは、間違えたときに戻せるかで決まる。外から見えるかは、[振る舞い](../Behavior/behavior.md)ごとに人が判定する。[割り方](../Split/split.md)は、ここで見込んだ外の巻き込みを、人が払う費用より先に比べる。

## Lean で読むもの

- `Exposed.lean`：`Behavior.Exposed`
- `Model.lean`：`Behavior.Change`・`Behavior.Change.name`・`Behavior.Change.Exposed`・`Behavior.changes`・`Task.exposedChanges`・`Task.outerReach`
- [割り方](../Split/split.md)の `Model.lean`：`Task.Plan.outerReach`・`Task.Plan.SplitNoWorse`

## まだ決めていないこと

- 外から見えるかを、人の判定ではなく、ユースケース（e2e で観測する高さ）に現れるかで決めるか。
