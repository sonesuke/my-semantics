import Knowledge.Development.Artifact.Model
import Knowledge.Development.Rule.Model

/-! # 変更要件のモデル

変更要件は、仕様をどう変えるか。Issue と PR の範囲が持つ。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.InformationArchitecture (Map)

/-- ファイル。断面の地図。葉はドキュメント・ソース・それ以外のどれか。PR が変えるのは、断面のこの部分である。 -/
structure Artifact.Files where
  map : Map Place  -- 断面の地図
  refs : List String → List (List String)  -- 置き場所の参照（`Artifact.refs`）

/-- 差分。操作ではなく前後の組にするのは、どの成果物に対する差分かを自分で示すため。 -/
structure Artifact.Diff where
  before : Artifact  -- 変更前
  after : Artifact   -- 変更後

/-- 変更要件。仕様をどう変えるか。ファイル（ドキュメント・ソース・それ以外）の変更は持たない。
変更前の状態を持たず変え方として持つのは、どの時点の成果物にも当てられるようにするため。
理由は差の正当化ではなく、要求の価値を述べる。
提案する要件は、変え方とは別に要件として持つ。変え方は、どの時点の要件の並びに当てても、提案する要件を加える。 -/
structure Artifact.ChangeRequest where
  proposed : List Requirement                         -- 提案する要件
  requirements : List Requirement → List Requirement  -- 要件の変え方
  proposed_mem : ∀ rs, ∀ r ∈ proposed, r ∈ requirements rs  -- 変え方は、提案する要件を加える
  behaviors : List Behavior → List Behavior           -- 振る舞いの変え方
  rules : List Rule → List Rule                       -- 設計ルールの変え方
  useCases : List UseCase → List UseCase              -- ユースケースの変え方
  derivedFrom : (Requirement → List Requirement.Basis) → Requirement → List Requirement.Basis  -- 要件の出どころの変え方
  constraints : List Constraint → List Constraint     -- 制約の変え方
  ruleBasis : (Rule → List Rule.Basis) → Rule → List Rule.Basis  -- 設計ルールの出どころの変え方
  justification : Justification                       -- なぜこの変更を求めるか

/-- 変更要件が提案する要件の葉。満たされたかは、葉の命題一つずつで判断できる。 -/
def Artifact.ChangeRequest.atoms (cr : Artifact.ChangeRequest) : List Proposition :=
  (cr.proposed.map Requirement.atoms).flatten

/-- 詰め終わった。提案する要件の葉がどれも形式的に検証できる。 -/
def Artifact.ChangeRequest.Refined (cr : Artifact.ChangeRequest) : Prop :=
  ∀ p ∈ cr.atoms, p.Formal

/-- 要件一つずつが、使う人から見た言葉（上のコンテキスト `upper`）で書かれている。
層で横に分けると内部の振る舞いの言葉になり、満たしても困りごとがどう解消するかが見えにくい。 -/
def Artifact.ChangeRequest.RequestWorded (cr : Artifact.ChangeRequest)
    (upper : Knowledge.DomainModeling.Context) : Prop :=
  ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ upper.words

/-- 上のコンテキストが断面のユースケースの語でできていれば、使う人から見た言葉で書かれているとは、要件の葉の語がどれもユースケースの語であること。 -/
theorem Artifact.ChangeRequest.requestWorded_iff_of_speaksUseCases {a : Artifact} {upper : DomainModeling.Context}
    (h : a.SpeaksUseCases upper) (cr : Artifact.ChangeRequest) :
    cr.RequestWorded upper ↔ ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ a.useCaseWords := by
  unfold Artifact.ChangeRequest.RequestWorded
  exact forall₂_congr fun _ _ => forall₂_congr fun w _ => h w

/-- 変更要件を当てた成果物。適用先 `a` に変更要件 `cr` を当て、ファイルを `fs` にしたもの。 -/
def Artifact.ChangeRequest.apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) : Artifact :=
  { requirements := cr.requirements a.requirements
    behaviors := cr.behaviors a.behaviors
    map := fs.map
    refs := fs.refs
    rules := cr.rules a.rules
    useCases := cr.useCases a.useCases
    derivedFrom := cr.derivedFrom a.derivedFrom
    constraints := cr.constraints a.constraints
    ruleBasis := cr.ruleBasis a.ruleBasis }

/-- 変更要件を、仕様に当てたもの。 -/
def Artifact.ChangeRequest.applySpec (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Artifact.Spec :=
  ⟨cr.requirements s.requirements, cr.behaviors s.behaviors, cr.rules s.rules, cr.useCases s.useCases,
    cr.derivedFrom s.derivedFrom, cr.constraints s.constraints, cr.ruleBasis s.ruleBasis⟩

/-- 変更要件を当てた成果物の仕様は、変更要件を仕様に当てたもの。 -/
theorem Artifact.ChangeRequest.spec_apply (cr : Artifact.ChangeRequest) (a : Artifact) (fs : Artifact.Files) :
    (cr.apply a fs).spec = cr.applySpec a.spec :=
  rfl

/-- 設計ルールを変える。仕様 `s` に当てると、設計ルールか、その出どころが変わる。
設計ルールは、要件を実現するときの枠なので、変えるには、変更要件がそれを明示的に求めていなければならない（`PullRequest.RulesRequested`）。 -/
def Artifact.ChangeRequest.ChangesRules (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Prop :=
  cr.rules s.rules ≠ s.rules ∨ cr.ruleBasis s.ruleBasis ≠ s.ruleBasis

/-- 何も変えない変更要件。何も提案せず、仕様をそのままにする。理由 `j` だけを持つ。 -/
def Artifact.ChangeRequest.keep (j : Justification) : Artifact.ChangeRequest where
  proposed := []
  requirements := id
  proposed_mem := by simp
  behaviors := id
  rules := id
  useCases := id
  derivedFrom := id
  constraints := id
  ruleBasis := id
  justification := j

/-- 何も変えない変更要件は、仕様をそのままにする。 -/
theorem Artifact.ChangeRequest.applySpec_keep (j : Justification) (s : Artifact.Spec) :
    (Artifact.ChangeRequest.keep j).applySpec s = s :=
  rfl

/-- 変更要件を当てた成果物は、提案した要件を、取り込まれた要件として持つ。 -/
theorem Artifact.ChangeRequest.proposed_mem_apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) {r : Requirement} (hr : r ∈ cr.proposed) :
    r ∈ (cr.apply a fs).requirements :=
  cr.proposed_mem a.requirements r hr

end Knowledge.Development
