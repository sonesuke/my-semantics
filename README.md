# my-semantics

ソフトウェア開発の知識を、Lean 4 の定義と定理として記述するリポジトリ。

## 構成

- `Knowledge/` — 知識の正本。定義・設計の理由・定理を Lean 4 で記述する。各フォルダに、その概念の説明を [Open Knowledge Format (OKF) v0.3](https://github.com/open-knowledge-format/open-knowledge-format) で並べて置く。トピックの一覧は [`Knowledge/index.md`](Knowledge/index.md) にある
- `lakefile.toml`・`lean-toolchain` — Lake のプロジェクト設定。`Knowledge/` の下のすべての `.lean` をビルドする
- `Tools/` — 検査のツール。`CheckDocNames.lean` は、md に書いた Lean の名前が実在するかを確かめる

## 開発環境

[Nix](https://nixos.org/) (flakes 有効) が必要。OKF の検査器 [`okfq`](https://github.com/sonesuke/okfq) は nixpkgs に無いため、flake の入力 `github:sonesuke/okfq/nixpkgs` からビルド済みのバイナリを取っている。

```sh
nix develop                                   # okfq・elan (Lean 4) と Nix 用ツール (nixfmt・statix・deadnix) が入った開発シェルに入る
lake build                                    # Lean のビルドと証明の検査 (CI と同じ)
okfq validate --strict --bundle Knowledge     # OKF 適合性の検査 (CI と同じ)
okfq deadlinks --bundle Knowledge             # バンドル内のリンク切れの検査 (CI と同じ)
okfq format --check --bundle Knowledge        # バンドルの整形の検査 (CI と同じ。整形は --check を外して走らせる)
lake exe check-doc-names                      # md の「Lean で読むもの」の名前が実在するかの検査 (CI と同じ)
nixfmt --check flake.nix                      # Nix ファイルの整形チェック (CI と同じ)
statix check flake.nix && deadnix --fail flake.nix # Nix ファイルの lint (CI と同じ)
```

[direnv](https://direnv.net/) + [nix-direnv](https://github.com/nix-community/nix-direnv) を使うと、初回に `direnv allow` するだけで、以降は `cd` 時に開発シェルが有効になる。

## 知識の書き方

- 概念ごとに、型・構造体・定義を置き、docstring に何を表すかと、そう定めた理由を書く。
- 構造体のフィールドの意味は、行末の `--` コメントで書く。設計の理由は構造体の docstring に書く。
- 宣言の名前は、ドット記法（`s.Healthy`）で書けるよう、扱う対象の型で付ける（例：`Repository.Healthy`）。置き場所は、名前ではなく概念で決める（`Repository.Healthy` は、それを確かめる Requestor の `Requestor/Model.lean` に置く）。そのため、名前から置き場所は引けない。名前を探すときは、説明の md の「Lean で読むもの」で入口の名前（定理でない宣言）の置き場所を見て、定理は入口の型の名前から Lean でたどる（`UseCase.Step.RunBy` の下に `.behavior_mem` がある）。
- モデルの意図は、定理として示す。docstring にだけ主張を書かない。定理にできない前提は、構造体のフィールドなどの前提として置く。
- 規則はどれも、規則の強さ（`Knowledge/Discipline/`）の段の持ち方のどれかで定め、段が定義の中に現れるようにする。
- 概念の説明は、`Knowledge/` の各フォルダに、フォルダ名をケバブケースにしたファイル名 (例：`Artifact/artifact.md`、`PullRequest/pull-request.md`。`Place.face` で定義している) で書く。frontmatter に `type` (必須)、`title`、`description`、`tags`、`sources`、`generated` を書く。
- 説明のもとになる Lean ファイルは frontmatter の `sources` に相対パスで書き、本文では Lean の名前をインラインコード (例：`` `Artifact.Correct` ``) で示す。
- 説明の md の「Lean で読むもの」は、置き場所のファイルごとに一行とし、そのファイルにある入口の名前（型・構造体・定義など、定理でない宣言）を並べる。定理と検算（`example`）は、入口からたどれるので並べない。ほかのフォルダのファイルの行は、そのフォルダの md へのリンクを付ける（例：`` [ユースケース](../UseCase/use-case.md)の `Enrich.lean`：`Factor.Enriches`・`UseCase.Coherent` ``）。名前のほかに、説明の言葉は書かない。名前が実在し、定理でないことは、`lake exe check-doc-names` が確かめる。
- 説明の md は、Lean の定義と docstring を言い直さない。定義は「Lean で読むもの」に名前で示し、md には Lean にない内容（概念どうしのつながりと読む順の案内、いくつもの定義にまたがる理由、例、まだ決めていないこと）だけを書く。言い直すと、手で書いた写しになり、ずれ得る（`Artifact.SingleSource`）。
- 見出しは、本文を読ませるための道しるべにする（`Artifact.DocumentsGuide`）。ファイルの要約は frontmatter の `description` に書く。
- トピックの目次（`index.md`）は、フォルダとファイルを、入れ子もそのまま、名前順に並べるだけにする。正本（Lean）にないまとまりや、読み方の説明は書かない。
