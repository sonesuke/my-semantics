---
type: concept
title: 文書の種類
description: PR の文書など。書き手と読者が共有する、文書の形の約束事。働き（どの問いにどう答えるか）の並びと、節をまたいだ文体の決まりを持つ。
tags:
  - documentation
  - genre
sources:
  - resource: ./Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-11-23T00:00:00Z"
---

# 文書の種類

文書の種類（`Genre`）は、PR の文書など、書き手と読者が共有する文書の形の約束事。[書き手](../../Writer/writer.md)は種類に従って書き、[読者](../../Reader/reader.md)は種類を期待して読む。読者が種類を知っていれば、何がどの順にあり、何は無いこともあるかが分かるので、どこに何があるかを探す負担が減る（[情報伝達](../../documentation.md)）。

## 読者の問いをどの節で受けるか

- 働き（`Move`）は、どの[話題](../../Role/role.md)に答える節かを持つ（`Move.answers`）。読者の役割の問いが、働きを通して節につながる。
- 文書が種類に従うかは、文書の側で確かめる（`Document.Conforms`、[文書](../document.md)）。
- 働きのふさわしい書き方（`Move.style`）は、[文体](../Style/style.md)の性質で書く。たとえば判断を求める節は、はい／いいえで答えられる形で書き、PR の検証は表で示す。

## 実例

種類の実例は、開発の PR の文書である（[PR](../../../Development/PullRequest/pull-request.md)）。

## Lean で読むもの

- `Model.lean`：`Move`・`Genre`
