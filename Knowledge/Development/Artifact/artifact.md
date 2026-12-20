---
type: concept
title: 成果物
description: 開発者が作り保守するもの。リポジトリの断面として扱い、仕様とファイルからなる。
tags:
  - development
  - artifact
sources:
  - resource: ./Model.lean
  - resource: ./Spec.lean
  - resource: ./SpecDocument.lean
  - resource: ./Diff.lean
  - resource: ./SingleSource.lean
  - resource: ./Structure.lean
  - resource: ./Correctness.lean
  - resource: ../Actor/Model.lean
  - resource: ../Behavior/Model.lean
  - resource: ../Requirement/Model.lean
  - resource: ../Constraint/Model.lean
  - resource: ../Rule/Model.lean
generated:
  by: claude/claude-opus-5-5
  at: "2026-12-13T00:00:00Z"
---

# 成果物

成果物（`Artifact`）は、リポジトリの断面で、仕様（`Artifact.Spec`）とファイル（断面の[地図](../../InformationArchitecture/Map/map.md)）からなる。

## 成果物のどこを読むか

- **今の仕様はどこで読めるか。** 仕様そのものを調べるなら `Artifact.Spec`、仕様の各項目がどの文書に書かれるかを調べるなら `Artifact.SpecInGenres` を読む。
- **前の版から何が変わったか。** ファイルの差は `Artifact.Diff`、仕様上の振る舞いの変化は `Behavior.changes` からたどる。
- **変更を受け入れる前に何を確かめるか。** 要件と振る舞いについては `Artifact.Correct`、設計ルールについては `Artifact.Conforms` を読む。
- **知りたいことを探せるか。** ファイルの配置を見直すときは `Artifact.WellMapped`、文書を開いてからの読み方は `Artifact.DocumentsGuide`、同じ事実を複数箇所で保守しているときは `Artifact.SingleSource` を読む。

## Lean で読むもの

- `Model.lean`：`Place`・`Artifact`・`Artifact.spec`・`Constraint.FulfilledIn`・`Artifact.places`・`Rule.ExpressedIn`・`Artifact.OperationsExpressed`・`Artifact.documents`・`Artifact.sources`・`Artifact.others`・`Artifact.code`
- `Spec.lean`：`Artifact.Spec`・`Artifact.Spec.Derived`・`Artifact.Spec.RulesGrounded`・`Artifact.Spec.ConstraintsRuled`・`Artifact.Spec.StateOn`・`Artifact.Spec.OneState`・`Artifact.Spec.UseCasesEnriched`・`Artifact.Spec.UseCasesBehave`・`Artifact.Spec.BehaviorsUsed`・`Artifact.Spec.UseCasesCoherent`・`Artifact.Spec.actors`
- `SpecDocument.lean`：`Artifact.Spec.Item`・`Artifact.Spec.Item.fact`・`Requirement.Basis.item`・`Artifact.specItems`・`Fact.Historical`・`Artifact.DocumentsCurrent`・`Artifact.Spec.Item.question`・`Artifact.Spec.Reader.purpose`・`Artifact.Spec.reader`・`Artifact.Spec.Kind`・`Artifact.Spec.Item.kind`・`Artifact.Spec.Kind.genre`・`Artifact.Spec.Item.StatedIn`・`Artifact.Spec.Item.PlacedIn`・`Artifact.SpecInGenres`・`Artifact.Spec.Kind.rank`・`Artifact.Spec.Item.ReferredBy`・`Artifact.Spec.Item.RefersTo`・`Artifact.SpecReferencesDown`
- `Diff.lean`：`Artifact.Files`・`Artifact.Diff`・`Behavior.Change`・`Behavior.Change.name`・`Behavior.Change.Exposed`・`Behavior.changes`
- `SingleSource.lean`：`Fact`・`Place.Has`・`Fact.level`・`Place.level`・`Artifact.Leveled`・`Place.DerivedFrom`・`Artifact.ChecksMatch`・`Place.Cites`・`Artifact.SyncedCopy`・`Artifact.JustifiedCopy`・`Artifact.SingleSource`
- `Structure.lean`：`Artifact.WellStructured`・`Artifact.DocumentsGuide`・`Artifact.placeAt`・`Artifact.pathOf`・`Artifact.uses`・`Place.kebab`・`Place.face`・`Artifact.WellMapped`
- `Correctness.lean`：`UseCase.RealizedIn`・`Proposition.Holds`・`Requirement.Holds`・`Artifact.Correct`・`Artifact.Conforms`
