---
type: concept
title: 規則の強さ
description: 規則を、型・条件・逸脱＋理由・程度のどの段で持つか。段の選び方と動かし方、段ごとの規則の持ち方（Typed・Accepts・Admits・NoWorse・NoWorseThan）、判定する者を定める。
tags:
  - discipline
  - rule
  - strength
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-06T00:00:00Z"
---

# 規則の強さ

規則は、どの強さで持つかを選ぶ。強い順に、型・条件・逸脱＋理由・程度の四つの段がある。開発も文章も、規則はここに定めた段のどれかで持つ。

## 段の比べ方

| 段                     | 破るとどうなるか                                                                                |
| ---------------------- | ----------------------------------------------------------------------------------------------- |
| 型（`Typed`）          | 起こらない                                                                                      |
| 条件（`Accepts`）      | 受け入れない。理由を書いても通らない                                                            |
| 逸脱＋理由（`Admits`） | 理由が妥当か（`Justification.Sound`、[理由](./Justification/justification.md)）を、人が判定する |
| 程度（`NoWorse`）      | 費用が増える                                                                                    |

## 段を動かした例

- トレードオフが見つかって、弱い段へ移した：文書が種類に従うことは、条件から程度へ移した（[情報伝達](../Documentation/documentation.md)）。
- 機械で判定できるようになって、強い段へ移した：写しを入れた PR がその時点の理由を持つことは、承認者の判定から型へ移した（[PR](../Development/PullRequest/pull-request.md)）。

## 書かないもの

- どの規則がどの段にあるかの対応表は、定義の写しになるので書かない。段は、それぞれの規則の定義の中に現れる。
- トレードオフがあるかは、Lean では定義しない。段を選ぶのは人である。
- 原理的に判定できることと、CI で実際に判定していることは、区別しない。

## Lean で読むもの

- `Model.lean`：`Typed`・`Accepts`・`Admits`・`NoWorse`・`NoWorseThan`
