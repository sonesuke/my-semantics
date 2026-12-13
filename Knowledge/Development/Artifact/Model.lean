import Knowledge.Development.Artifact.Spec
import Knowledge.Development.Actor.Genre
import Knowledge.Development.UseCase.Genre
import Knowledge.Development.Behavior.Genre
import Knowledge.Development.Constraint.Genre
import Knowledge.Development.Rule.Genre
import Knowledge.Development.Requirement.Genre
import Knowledge.InformationArchitecture.Model
import Knowledge.Development.Source.Model

/-! # 成果物のモデル

成果物は、リポジトリの断面（ある時点のブランチの中身）として扱う。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts Admits Justification)

open Knowledge.Documentation (Document)
open Knowledge.InformationArchitecture (Map)

/-! ## 成果物 -/

/-- 置き場所。断面のファイル（地図の葉）で、事実を置ける所。ドキュメント・ソース・それ以外のどれかである。 -/
inductive Place where
  | document (d : Document)  -- ドキュメント
  | source (s : Source)      -- ソース
  | other (o : Other)        -- それ以外

/-- 成果物。開発者が作り、保守するもの。ルール（`Rule`）を持つが、定めない。
断面は、ディレクトリとファイルの地図（`Map`）として持つ。地図の葉は置き場所（ドキュメント・ソース・それ以外のどれか）で、
ドキュメント・ソース・それ以外の並びは、地図の葉から求める（同じものを別々に持たない）。
決定論的に生成され、手を加えないもの（`flake.lock`、`package-lock.json` など）は含めない。生成の入力には断面の外（その時点の上流）を
含めてよい。手を加えないので保守の対象でなく、入力から求まるので事実の置き場所でもないため。 -/
structure Artifact where
  spec : Artifact.Spec             -- 仕様
  map : Map Place                  -- 断面の地図（葉はドキュメント・ソース・それ以外）
  refs : List String → List (List String)  -- 道 `p` の置き場所が参照する置き場所の道（Lean の import と md の `sources`）

/-- 断面の置き場所の並び。地図の葉（ファイル）を、地図の順に並べる。 -/
def Artifact.places (a : Artifact) : List Place :=
  a.map.files

/-- ドキュメント。地図の葉のうち、ドキュメントであるもの。 -/
def Artifact.documents (a : Artifact) : List Document :=
  a.places.filterMap fun | .document d => some d | _ => none

/-- 置き場所がソースなら、そのソース。 -/
def Place.source? : Place → Option Source
  | .source s => some s
  | _ => none

/-- ソース。地図の葉のうち、ソースであるもの。 -/
def Artifact.sources (a : Artifact) : List Source :=
  a.places.filterMap Place.source?

/-- `u.ExpressedIn l` は「ルール `u` が、置き場所 `l` に表現されている」（運用ルールのドキュメントや IaC など）。 -/
opaque Rule.ExpressedIn : Rule → Place → Prop

/-- 運用ルールが表現されている。どの運用ルールも、断面の置き場所のどれかに表現されている（条件の段）。 -/
def Artifact.OperationsExpressed : Artifact → Prop :=
  Accepts fun a => ∀ u ∈ a.spec.rules, u.kind = .operation → ∃ l ∈ a.places, u.ExpressedIn l

/-- 制約が成果物で充足されている。そこから来る要件があり、その要件を出どころに持つルールがあって、
設計ルールならどのソースも守るか理由を書き、運用ルールなら成果物に表現されている。実際に守られているか（監査）は問わない。 -/
def Constraint.FulfilledIn (c : Constraint) (a : Artifact) : Prop :=
  ∃ r ∈ a.spec.requirements, Requirement.Basis.constraint c ∈ r.basis ∧ ∃ u ∈ a.spec.rules, r ∈ u.basis ∧
    (u.kind = .design → ∀ s ∈ a.sources, Admits (u.ConformedBy s) (s.exemption u = some ·)) ∧
    (u.kind = .operation → ∃ l ∈ a.places, u.ExpressedIn l)

/-- それ以外。地図の葉のうち、ドキュメントでもソースでもないもの（人が書く設定、画像など）。 -/
def Artifact.others (a : Artifact) : List Other :=
  a.places.filterMap fun | .other o => some o | _ => none

/-- 実装全体。ソースのコードの並び。振る舞いは、これが実現する。 -/
def Artifact.code (a : Artifact) : List Implementation :=
  a.sources.flatMap Source.code

end Knowledge.Development
