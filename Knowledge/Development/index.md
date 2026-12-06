# Development

開発の知識。成果物を変えていく流れを扱う。

## 構成

まず、変更の対象と、変更を判断する土台を述べ、続いて変更の流れと、流れを横断するものを、最後に流れにかかわる役割（Issue を書く Requestor、PR を書き費用を払う開発者）を述べる。

- 土台
  - [要件](./Requirement/requirement.md) — 成果物が満たすべき条件。提案され、取り込まれ、一部はリジェクトされる
  - [成果物](./Artifact/artifact.md) — 変更の対象。取り込まれた要件・振る舞い・ファイル（ドキュメント・ソース・それ以外）・設計ルールと、その変更要件。正しさ・適合・SSoT
  - [検証](./Verification/verification.md) — 変更後の要件・振る舞い・ルールを確かめたか、確かめない理由
- 変更の流れ
  - [Issue](./Issue/issue.md) — 変更要件を持ち、変更を求める
  - [PR](./PullRequest/pull-request.md) — 変更を引き受け、承認を求める。いつもの PR・親の PR・破棄の PR の選言で、入れ先へ取り込むか破棄するかを提案する。承認者が読む PR の文書も扱う
  - [リポジトリ](./Repository/repository.md) — ブランチの集まり。main も幹というブランチで、どのブランチも役割・分かれ元・出来事の履歴を持つ
- 変更の流れを横断するもの
  - [既定路線と逸脱](./Deviation/deviation.md) — 変更の理由が正当化する、既定路線との差。PR に限らない抽象の変更の上で定め、PR はそれを使う。見積もりとの比較と、見積もりを超えない変更の積み重ね
  - [リファクタリング](./Refactoring/refactoring.md) — 要件・振る舞い・ルールを変えず、区域のソースの費用を下げる活動。要求の PR の土台になる
- [このモデルと GitHub](./GitHub/github.md) — このモデルを実現する GitHub との縦の境界。GitHub が実現しきれていないところ
- [Requestor](./Requestor/requestor.md) — Issue の書き手。なぜを持ち、Issue の構造を健全に保ち、仕事をキックし続ける
- [開発者](./Developer/developer.md) — これからソースを読む人。ルールとソースの費用と、ゲートキーパーとしての承認者

PR の文書は、文章の知識（[Documentation](../Documentation/index.md)）の考え方を PR に当てはめたものである。

開発の規則は、規則の強さ（[Discipline](../Discipline/index.md)）の段で定める。逸脱に添える[理由](../Discipline/Justification/justification.md)も、そこに置く。

このモデルと GitHub は、ドメインモデリング（[DomainModeling](../DomainModeling/index.md)）のコンテキストとして書く。
