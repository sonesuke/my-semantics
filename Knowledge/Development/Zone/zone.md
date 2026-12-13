---
type: concept
title: 区域
description: 断面の地図の節の並びで、触れてよい場所を渡す。区域の置き場所とソース、区域の外で一致する二つの断面を問う。
tags: [development, zone]
sources:
  - resource: ./Model.lean
  - resource: ../Artifact/Model.lean
generated: { by: "claude/claude-opus-5-5", at: "2026-12-13T00:00:00Z" }
---

# 区域

区域は、[地図](../../InformationArchitecture/Map/map.md)の節の並び（`Map.Zone`）を、[成果物](../Artifact/artifact.md)の断面に当てたものである。

## Lean で読むもの

- 区域の置き場所とソース：`Artifact.zonePlaces`・`Artifact.zoneSources`・`Artifact.outsideSources`・`Artifact.zonePlaces_whole`
- 区域の外で一致する：`Artifact.SameOutside`・`Artifact.SameOutside.outsideSources_eq`・`Artifact.sameOutside_whole`

## ほかとのつながり

- 区域は、Issue が触れてよい場所を渡すのに使う（`Issue.zone`、[Issue](../Issue/issue.md)）。
- 区域のソースの費用と、区域の中でソースが最小であることは、[開発者](../Developer/developer.md)が持つ。
