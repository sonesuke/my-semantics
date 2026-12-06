# Documentation

文章の知識。情報伝達としての文書を扱う。

## 構成

まず全体像として、書き手・文書・読者の間に成り立つ性質を述べ、続いて3者それぞれを述べ、最後に3者の土台になる形を述べる。フォルダの構成も、これに合わせている。全体像は `Documentation/` の直下（`Model.lean`・`Theorems.lean`）に置き、3者（`Writer/`・`Document/`・`Reader/`）と3者の土台になる形（`Block/`・`Map/`）は、それぞれのフォルダに置く。

- 全体像（`Documentation/` の直下）
  - [情報伝達](./communication.md) — 受け入れの条件（意味を保つ・目的を果たせる）と、コスト（種類・語彙）
- 書き手（`Writer/`）
  - [書き手](./Writer/writer.md) — 内容と従う種類を持ち、内容を節にする
  - [内容](./Writer/Content/content.md) — 伝えたい事柄の並び
- 文書（`Document/`）
  - [文書](./Document/document.md) — どの種類の文書かと、節（見出しと本文と下の節）。種類に従うこと
  - [文書の種類](./Document/Genre/genre.md) — 働き（答える問い・文体・省いてよいか）と、その並び
  - [文体](./Document/Style/style.md) — 形・言葉遣い・文の組み立て
- 読者（`Reader/`）
  - [読者](./Reader/reader.md) — 役割で読む人。読み終えたモデルと、読む費用にかかわる性質
  - [役割](./Reader/Role/role.md) — 目的と、目的が必要とする話題
  - [頭の中のモデル](./Reader/MentalModel/mental-model.md) — 読者が節を読み取って作るもの
- 3者の土台になる形
  - [ブロックの木](./Block/block.md) — 人が読むもの（ドキュメントもソースも）の共通の形。見出し・中身・下のブロックと、読ませるか（`Block/`）。文書の節も、この形で読む
  - [地図](./Map/map.md) — ディレクトリとファイルの名前の木。何も開かずに全体が見え、どの節も区域（その下のファイル）を指し、節の並びも区域になる。探す費用と、よく地図になっていること（`Map/`）。文書ではなく、文書やソースを探すときに読む

種類の実例は、開発の [PR の文書](../Development/PullRequest/pull-request.md)である。
