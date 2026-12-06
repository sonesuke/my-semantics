import Knowledge.Development.Developer.Deviation

/-! # リファクタリング

費用を下げる仕事は、二つに分かれる。要求の PR は、変更の周り（Issue の区域の中）を整える。リファクタリングは、変更と関係ない場所まで含めて、
区域のソースを組み替える。リファクタリングの Issue（`Issue.Kind.refactoring`）は、なぜ（区域の読む費用が高いこと）と区域を持ち、
変更要件を持たない。

| | 縛り | 終わったか |
| --- | --- | --- |
| 段 | 条件（`Accepts`） | 程度（`NoWorse`） |
| 中身 | 要件・振る舞い・ルールを変えない（`PullRequest.Keeps`） | 区域のソースの費用が、変更前より大きくない |

ルールの変更は、リファクタリングに含めない。ルールを変えると、覚える費用もソースを読む費用も変わり、ソースの組み替えとは別の判断になるため。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts NoWorse)

/-- 区域の費用が大きくない（リファクタリングの終わったか）。変更後の成果物の区域のソースの費用が、作った時点の成果物より大きくない。
程度の段に置き、線を引かない。費用は開発者で決まるので、開発者 `c` を取る。 -/
def PullRequest.ZoneNoWorse (c : Developer) (p : PullRequest) : Prop :=
  NoWorse (Artifact.zoneSourceCost c p.issue.zone) p.result p.base

/-- リファクタリングする。リファクタリングの Issue に応え、解決し（縛り：変えず、正しく、ルールに適合する）、区域の費用が大きくない。
解決（`PullRequest.Resolves`）は条件の段だけで決まり、リポジトリが Issue を解決済みとするのに使う。区域の費用は程度なので、
解決の判断には入れず、ここで添える。 -/
def PullRequest.Refactors (c : Developer) (p : PullRequest) : Prop :=
  p.issue.Refactoring ∧ p.Resolves ∧ p.ZoneNoWorse c

/-- リファクタリングする PR は、変えない（縛り）。 -/
theorem PullRequest.Refactors.keeps {c : Developer} {p : PullRequest} (h : p.Refactors c) : p.Keeps :=
  ((p.resolves_iff_of_refactoring h.1).mp h.2.1).1

/-- 縛りを破った PR は、リファクタリングの Issue を解決しない（条件の段：理由を書いても通らない）。 -/
theorem PullRequest.not_resolves_of_not_keeps {p : PullRequest} (h : p.issue.Refactoring) (hk : ¬p.Keeps) :
    ¬p.Resolves :=
  fun hr => hk ((p.resolves_iff_of_refactoring h).mp hr).1

end Knowledge.Development
