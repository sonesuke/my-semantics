---
type: concept
title: 検査設計
description: 仕様を変えたときに、どの検査を見直せばよいかを対の文書からたどる。
tags: [development, quality-assurance]
sources:
  - resource: ./Model.lean
  - resource: ./Genre.lean
  - resource: ../Artifact/Spec.lean
generated: { by: "openai/codex", at: "2026-12-19T05:19:00Z" }
---

# 検査設計

## validate に出力形式を足すとき

[振る舞い](../Behavior/behavior.md)の期待値の表に、出力形式の水準として `json` を足したとする。対の検査設計で「機械向け」と言い直すと、どの行を受け持つかを読むたびに対応を推測することになる。`json` のまま、次のように分担する。

- 文書の中身だけで決まる診断は、core の自動テストで確かめる。
- `--format json` を渡したときの終了コードは、CLI を起動する自動テストで確かめる。
- パイプの先から JSON がどう見えるかは、人が実際に出力を受け取って確かめる。

一つの行を複数の項目から読めることもある。逆に、どの項目にも現れない行があれば「覆わない部分」で理由を探す。分担に漏れがなくても、core のテストだけで終了コードまで確かめられるかは「判断」を読んで人が決める。

## 操作をまたぐときに読む文書

初めて使う人が診断を頼りに文書を直せるかを知りたいなら、[ユースケース](../UseCase/use-case.md)の対を開く。[ペルソナ](../Persona/persona.md)に正解の操作列まで教えると、目的から操作を選べるかが分からなくなる。一方、診断に機密情報を含めてはならないという外からの条件をたどる入口は、[制約](../Constraint/constraint.md)の対にある。

## Lean で読むもの

- `Model.lean`：`TestDesign.Target`・`TestDesign.Target.Case`・`TestDesign.Method`・`TestDesign.Item`・`TestDesign.Item.Covers`・`TestDesign`・`TestDesign.Covers`
- `Genre.lean`：`TestDesign.Move.target`・`TestDesign.Move.items`・`TestDesign.Move.omissions`・`TestDesign.Move.judgment`・`TestDesign.genre`・`TestDesign.Target.item`・`TestDesign.RefersTo`・`TestDesign.StatedIn`・`Artifact.DesignPair`・`TestDesign.Subject`・`Artifact.DesignsPaired`
- [成果物](../Artifact/artifact.md)の `Spec.lean`：`Artifact.Spec.targets`・`Artifact.Spec.Covered`
