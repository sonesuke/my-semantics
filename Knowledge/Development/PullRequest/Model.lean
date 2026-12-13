import Knowledge.Development.Correctness.Model
import Knowledge.Development.SingleSource.Model
import Knowledge.Development.Task.WorkArea
import Knowledge.Development.Task.ChangeRequest
import Knowledge.Development.Issue.Model
import Knowledge.Development.Verification.Model
import Knowledge.Development.Conformance.Model
import Knowledge.Development.Deviation.Model

/-! # PRのモデル

PRは、足りない部分を書いていなければ作れない。レビューできるものだけをPRとする。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits Accepts NoWorse NoWorseThan)
open Knowledge.Documentation (Topic Diction Style)

/-! ## CI -/

/-- CI結果。CIは自動で走るので、その結果は観測されたものとして証拠に使ってよい。 -/
structure PullRequest.CI where
  results : List Evidence               -- CI結果
  observed : ∀ e ∈ results, e.Observed  -- 観測されたこと

/-- CI が通った。CI が走り終わり、どの検査も通った。実行中や失敗のままでは、通っていない。
取り込む前に通っていなければならない（`ProjectManager.Norm.ciPassed`）。 -/
opaque PullRequest.CI.Passed : PullRequest.CI → Prop

/-! ## 範囲 -/

/-- 範囲。このPRが引き受ける変更要件。Issueのとおりであるか、変えた理由を持つ（逸脱の段）。
変えたなら、変えた変更要件と、なぜ変えたかの理由を持つ。変更要件の理由は「なぜこの変更をするか」のままにする。 -/
structure PullRequest.Scope (issue : Issue) where
  changeRequest : Artifact.ChangeRequest                                          -- 引き受けた変更要件
  justification : Option Justification                                            -- 変えた理由
  admits : Admits (changeRequest = issue.changeRequest) (justification = some ·)  -- Issueのとおりか、変えた理由を持つ

/-! ## ブランチの逸脱 -/

/-- ブランチの逸脱。ブランチの決まりから外れる行為。release・hotfix のように、外れることに理由がある場合のためにある。
逸脱は、Justification が必要な行為でしかない。どれも、それを運ぶ PR の逸脱として理由を持つ。 -/
inductive PullRequest.BranchDeviation where
  | offOrigin        -- 分かれ元以外へ入れる
  | foreignUpdate    -- 分かれ元以外から取り込む（そのブランチを上へ入れる PR が負う）
  | closesLongLived  -- 閉じない役割のブランチを閉じる
  | intoWork         -- 作業ブランチが子の PR を受ける
  | offParent        -- 子の Issue に応える PR を、親のブランチへ入れない（親のブランチを持たない親 Issue も含む）
  deriving DecidableEq

/-! ## 写しの逸脱 -/

/-- 写しの逸脱。作った時点の断面になかった理由つきの写し（`Artifact.JustifiedCopy`）を、結果の断面に入れること。
写しのそばの理由は「そうあり続ける理由」で、写しを入れた PR には「その時点の理由」が要る。二つは別の事実なので、
PR の逸脱として、その時点の理由を持つ。 -/
structure PullRequest.CopyDeviation where
  origin : Place  -- 正本
  copy : Place    -- 写し

/-- 写しを入れた。作った時点の断面 `base` になかった理由つきの写しが、結果の断面 `result` にある。 -/
def PullRequest.CopyDeviation.Introduced (d : PullRequest.CopyDeviation) (base result : Artifact) : Prop :=
  result.JustifiedCopy d.origin d.copy ∧ ¬base.JustifiedCopy d.origin d.copy

/-! ## 作業領域の逸脱 -/

/-- 作業領域の外に触れた。結果の断面が、Issue の作業領域（`Issue.workArea`）の外で、作った時点の断面と一致しない。
PR が整えるのは作業領域の中までで、作業領域の外に触れるには理由が要る（範囲を変えた `PullRequest.Rescoped` と同じ形）。 -/
def PullRequest.Body.OutOfWorkArea (issue : Issue) (base result : Artifact) : Prop :=
  ¬Artifact.SameOutside issue.task.workArea base result

/-! ## 本文 -/

/-- 本文。Issue、作った時点の成果物 `base`、変更後のファイル `fs` に依存し、その変更の検証しか持てない。
CI結果 `ci` にも依存し、検証ではCI結果を書き写さずに証拠として使える。
入れた理由つきの写しも、結果の断面から決まるので、どれにも理由を持たせ、書かずに済ませられないようにする。
作業領域の外に触れたかも、結果の断面から決まるので、触れたなら理由を持たせる。
見積もりは既定路線のルールとソースの費用で、既定路線のソースはないので提案者が見積もる。 -/
structure PullRequest.Body (issue : Issue) (base : Artifact) (fs : Artifact.Files)
    (ci : PullRequest.CI) where
  scope : PullRequest.Scope issue                                                           -- 範囲
  verification : Verification ⟨base, scope.changeRequest.apply base fs⟩ ci.results  -- 検証
  conformance : ConformanceCheck ⟨base, scope.changeRequest.apply base fs⟩ ci.results  -- 適合の検査
  estimate : Nat                                                                            -- 既定路線の費用の見積もり
  implementationJustification : Justification                                               -- 費用が見積もりを超えてよい理由
  branchDeviations : List (PullRequest.BranchDeviation × Justification)                     -- ブランチの逸脱と、その理由
  copyDeviations : List (PullRequest.CopyDeviation × Justification)                         -- 写しの逸脱と、その時点の理由
  copies : ∀ d : PullRequest.CopyDeviation,                                                -- 入れた理由つきの写しは、どれも理由を持つ
    Admits (¬d.Introduced base (scope.changeRequest.apply base fs)) fun j => (d, j) ∈ copyDeviations
  workAreaJustification : Option Justification                                                  -- 作業領域の外に触れた理由
  workArea : Admits (¬PullRequest.Body.OutOfWorkArea issue base (scope.changeRequest.apply base fs))  -- 作業領域の外に触れないか、触れた理由を持つ
    (workAreaJustification = some ·)

/-- 要約。本文に依存させ、その本文の要約でしかあり得ないようにする。 -/
opaque PullRequest.Summary {issue : Issue} {base : Artifact} {fs : Artifact.Files}
  {ci : PullRequest.CI} : PullRequest.Body issue base fs ci → Type

/-! ## PR -/

/-- PR。Issue が伝える Task を引き受け、作った時点の成果物に対するファイルの変更と範囲を持つ。
出し元のブランチの変更を、入れ先のブランチへ取り込むことを提案する。作った時点の成果物は、入れ先のその時点の成果物である
（`Repository.Based`）。本文が作った時点の成果物に依存する型なので、成果物はフィールドとして持ち、入れ先との一致は決まりとして求める。 -/
structure PullRequest where
  issue : Issue                                          -- 応えるIssue
  source : String                                        -- 出し元のブランチ
  target : String                                        -- 入れ先のブランチ
  point : Nat                                            -- 作った時点（入れ先の履歴の、先頭からの出来事の数）
  base : Artifact                                        -- 作った時点の成果物
  files : Artifact.Files                                 -- 変更後のファイル（断面の地図）
  ci : PullRequest.CI                                    -- CI結果
  body : PullRequest.Body issue base files ci            -- 本文
  title : PullRequest.Summary body                       -- タイトル（本文の要約）

/-- PR が引き受ける作業。Issue から読み取る。 -/
def PullRequest.task (p : PullRequest) : Task := p.issue.task

/-- 引き受けた変更要件 -/
def PullRequest.changeRequest (p : PullRequest) : Artifact.ChangeRequest :=
  p.body.scope.changeRequest

/-- 変更後の成果物 -/
def PullRequest.result (p : PullRequest) : Artifact :=
  p.changeRequest.apply p.base p.files

/-- 成果物の差分 -/
def PullRequest.artifactDiff (p : PullRequest) : Artifact.Diff :=
  ⟨p.base, p.result⟩

/-- 適用可能。PR の作った時点の成果物が、当てる先の成果物 `a` と同じである。 -/
def PullRequest.Applicable (p : PullRequest) (a : Artifact) : Prop :=
  p.base = a

/-- 範囲を変えた。引き受けた変更要件が、Issueの変更要件と違う。 -/
def PullRequest.Rescoped (p : PullRequest) : Prop :=
  p.changeRequest ≠ p.issue.changeRequest

/-- 作業領域の外に触れた。結果の断面が、Issue の作業領域の外で、作った時点の断面と一致しない。 -/
def PullRequest.OutOfWorkArea (p : PullRequest) : Prop :=
  PullRequest.Body.OutOfWorkArea p.issue p.base p.result

/-- 作業領域の外に触れた PR は、触れた理由を持つ。 -/
theorem PullRequest.zoneJustification_of_outOfZone {p : PullRequest} (h : p.OutOfWorkArea) :
    ∃ j, p.body.workAreaJustification = some j :=
  p.body.workArea.resolve_left (Classical.not_not.mpr h)

/-- 届ける。引き受けた範囲の変更要件を当てた変更後の成果物が、正しく、ルールに適合する。
Issue の変更要件どおりかは問わない（それは解決する `PullRequest.Resolves`）。 -/
def PullRequest.Delivers (p : PullRequest) : Prop :=
  p.result.Correct ∧ p.result.Conforms

/-- 解決する。Issueの変更要件を実現する。変更後の仕様が、作った時点の仕様に Issue の変更要件を当てたものになり、
変更後の成果物が正しく、ルールに適合する。仕様の一致で書くので、仕様が増えても、解決を使う証明は変わらない。 -/
def PullRequest.Resolves (p : PullRequest) : Prop :=
  p.result.spec = p.issue.changeRequest.applySpec p.base.spec ∧ p.result.Correct ∧ p.result.Conforms

/-- 解決するなら、変更後の要件は、作った時点の要件に Issue の変更要件の変え方を当てたもの。 -/
theorem PullRequest.Resolves.requirements_eq {p : PullRequest} (h : p.Resolves) :
    p.result.requirements = p.issue.changeRequest.requirements p.base.requirements :=
  congrArg Artifact.Spec.requirements h.1

/-- 変えない（リファクタリングの縛り）。変更後の成果物の仕様が、作った時点の成果物と同じ。条件の段に置き、
破れば受け入れない。仕様を変えたいなら、変更の Issue にする。 -/
def PullRequest.Keeps : PullRequest → Prop :=
  Accepts fun p => p.result.spec = p.base.spec

/-- リファクタリングの Issue に応える PR が解決するとは、変えず（縛り）、変更後の成果物が正しく、ルールに適合すること。
Issue の変更要件が何も変えない変更要件なので、Issue の変更要件どおりに実現することが、変えないことになる。 -/
theorem PullRequest.resolves_iff_of_refactoring (p : PullRequest) (h : p.issue.Refactoring) :
    p.Resolves ↔ p.Keeps ∧ p.result.Correct ∧ p.result.Conforms := by
  obtain ⟨j, hj⟩ := Issue.changeRequest_of_refactoring h
  have hk : p.issue.changeRequest.applySpec p.base.spec = p.base.spec := by
    rw [hj, Artifact.ChangeRequest.applySpec_keep]
  simp only [PullRequest.Resolves, PullRequest.Keeps, Accepts, hk]

/-- 範囲を変えていなければ、届けることと解決することは一致する。 -/
theorem PullRequest.delivers_iff_resolves (p : PullRequest) (h : ¬p.Rescoped) :
    p.Delivers ↔ p.Resolves := by
  have hs : p.changeRequest = p.issue.changeRequest := Classical.not_not.mp h
  simp [PullRequest.Delivers, PullRequest.Resolves, PullRequest.result, Artifact.ChangeRequest.spec_apply, hs]

/-- 届けるなら、引き受けた変更要件の提案する要件は、変更後の成果物で成り立つ。 -/
theorem PullRequest.Delivers.proposed_holds {p : PullRequest} (h : p.Delivers)
    {r : Requirement} (hr : r ∈ p.changeRequest.proposed) : r.Holds p.result :=
  h.1.1 r (p.changeRequest.proposed_mem_apply p.base p.files hr)

/-- 解決するなら、Issue が提案する要件は、変更後の成果物で成り立つ。 -/
theorem PullRequest.Resolves.requirements_hold {p : PullRequest} (h : p.Resolves)
    {r : Requirement} (hr : r ∈ p.issue.requirements) : r.Holds p.result := by
  have hm : r ∈ p.result.requirements := by
    rw [h.requirements_eq]
    exact p.issue.changeRequest.proposed_mem p.base.requirements r hr
  exact h.2.1.1 r hm

/-! ## 設計ルールの変更

設計ルールは、要件を実現するときの枠である。要件が設計ルールを変えうるのは、そうしろという明確な要請があるときだけで、
要請がなければ、要件は今ある設計ルールを満たす形で実現する。要請は、Issue の変更要件が設計ルールを変えることで表す
（`Artifact.ChangeRequest.ChangesRules`。leaf の Issue の「変更要件」の節が、どの設計ルールに従い、どれを変えるかを示す）。 -/

/-- ルールを変えた。変更後の成果物の、ルールか、その出どころか、判断が、作った時点と違う。 -/
def PullRequest.ChangesRules (p : PullRequest) : Prop :=
  p.result.rules ≠ p.base.rules ∨ p.result.ruleBasis ≠ p.base.ruleBasis ∨ p.result.ruleJudgment ≠ p.base.ruleJudgment

/-- 設計ルールの変更は、要請による（条件の段）。PR が設計ルールを変えるなら、応える Issue の変更要件が、作った時点の仕様で、
設計ルールを変える。範囲を変えても（`PullRequest.Rescoped`）、理由があっても、要請のない変更は受け入れない。
設計ルールを変えたくなったら、Issue に要請を書いてからにする。 -/
def PullRequest.RulesRequested : PullRequest → Prop :=
  Accepts fun p => p.ChangesRules → p.issue.changeRequest.ChangesRules p.base.spec

/-- 解決する PR は、設計ルールの変更が要請による。変更後の仕様が、Issue の変更要件を当てたものになるため。 -/
theorem PullRequest.Resolves.rulesRequested {p : PullRequest} (h : p.Resolves) : p.RulesRequested := by
  have hr : p.result.rules = p.issue.changeRequest.rules p.base.rules := congrArg Artifact.Spec.rules h.1
  have hb : p.result.ruleBasis = p.issue.changeRequest.ruleBasis p.base.ruleBasis :=
    congrArg Artifact.Spec.ruleBasis h.1
  have hj : p.result.ruleJudgment = p.issue.changeRequest.ruleJudgment p.base.ruleJudgment :=
    congrArg Artifact.Spec.ruleJudgment h.1
  intro hc
  simpa [PullRequest.ChangesRules, Artifact.ChangeRequest.ChangesRules, Artifact.spec, hr, hb, hj] using hc

/-- 要請がなければ、解決する PR は設計ルールを変えず、変更後のどのソースも、作った時点の設計ルールに適合する。
要件は、今ある設計ルールを満たす形で実現される。 -/
theorem PullRequest.Resolves.conforms_base_rules {p : PullRequest} (h : p.Resolves)
    (hn : ¬p.issue.changeRequest.ChangesRules p.base.spec) :
    p.result.rules = p.base.rules ∧ ∀ r ∈ p.base.rules, r.kind = .design → ∀ s ∈ p.result.sources,
      Knowledge.Discipline.Admits (r.ConformedBy s) (s.exemption r = some ·) := by
  have hr : p.result.rules = p.issue.changeRequest.rules p.base.rules := congrArg Artifact.Spec.rules h.1
  have he : p.result.rules = p.base.rules := by
    rw [hr]
    exact Classical.byContradiction fun hne => hn (.inl hne)
  refine ⟨he, fun r hrm hk s hs => h.2.2 r (he ▸ hrm) hk s hs⟩

/-! ## 範囲と、Issue の要件一つずつ

範囲の表の行は、Issue の要件一つ（葉の命題）ずつ。Issue の要件一つずつと、範囲の要件一つずつを比べる。 -/

/-- 範囲の要件一つずつ。引き受けた変更要件の提案する要件の葉。 -/
def PullRequest.scopeAtoms (p : PullRequest) : List Proposition :=
  p.changeRequest.atoms

open Classical in
/-- 引き受けた要件。Issue の要件のうち、範囲にもあるもの。 -/
noncomputable def PullRequest.coveredAtoms (p : PullRequest) : List Proposition :=
  p.issue.atoms.filter fun q => decide (q ∈ p.scopeAtoms)

open Classical in
/-- 引き受けなかった要件。Issue の要件のうち、範囲にないもの。 -/
noncomputable def PullRequest.uncoveredAtoms (p : PullRequest) : List Proposition :=
  p.issue.atoms.filter fun q => decide (q ∉ p.scopeAtoms)

open Classical in
/-- 足した要件。範囲の要件のうち、Issue にないもの。 -/
noncomputable def PullRequest.addedAtoms (p : PullRequest) : List Proposition :=
  p.scopeAtoms.filter fun q => decide (q ∉ p.issue.atoms)

/-- Issue の要件は、どれも、引き受けたか、引き受けなかったかのどちらか。 -/
theorem PullRequest.mem_covered_or_uncovered (p : PullRequest) {q : Proposition}
    (hq : q ∈ p.issue.atoms) : q ∈ p.coveredAtoms ∨ q ∈ p.uncoveredAtoms := by
  by_cases h : q ∈ p.scopeAtoms
  · exact .inl (by simp [PullRequest.coveredAtoms, hq, h])
  · exact .inr (by simp [PullRequest.uncoveredAtoms, hq, h])

/-- 範囲を変えていなければ、引き受けなかった要件も、足した要件もない。 -/
theorem PullRequest.uncovered_added_nil (p : PullRequest) (h : ¬p.Rescoped) :
    p.uncoveredAtoms = [] ∧ p.addedAtoms = [] := by
  have hs : p.changeRequest = p.issue.changeRequest := Classical.not_not.mp h
  have he : p.scopeAtoms = p.issue.atoms := by
    simp [PullRequest.scopeAtoms, Issue.atoms, hs]
  constructor
  · simp [PullRequest.uncoveredAtoms, he]
  · simp [PullRequest.addedAtoms, he]

/-- 提案。PR は、出し元のブランチを入れ先へ取り込むか、破棄するかを提案する。承認されたら、提案どおりに実行する。 -/
inductive PullRequest.Proposal where
  | integrate  -- 取り込み
  | discard    -- 破棄
  deriving DecidableEq

/-- 承認。人間がPRを受け入れる判断。正しさ、理由と見積もりの妥当さ、要求の価値はここで判断する。
範囲を変えたPRの承認は、その範囲の変更を認めることでもある。 -/
opaque PullRequest.Approval : PullRequest → Type

/-- 承認されたPR -/
abbrev PullRequest.Approved := (p : PullRequest) × PullRequest.Approval p

/-! ## 既定路線と逸脱

PR は、変更の一つ（`Change`）である。既定路線と、見積もりとの比較は、PR を変更として見て、逸脱の考え方（`Deviation/`）を当てる。
既定路線で当てる変更要件は Issue の変更要件、作業領域は Issue の作業領域で、PR が引き受けた変更要件ではない。
逸脱の個々の種類（範囲・検証・見積もり・ブランチ・写し・作業領域）は、PR が何をしたかという PR の性質なので、ここで集める。 -/

/-- PR を変更として見たもの。作った時点と変更後の成果物、既定路線で当てる Issue の変更要件と作業領域、見積もりと、超えてよい理由。 -/
def PullRequest.change (p : PullRequest) : Change :=
  ⟨p.base, p.result, p.issue.changeRequest, p.issue.workArea, p.body.estimate, p.body.implementationJustification⟩

/-- PR の既定路線。PR を変更として見たときの既定路線（`Change.DefaultMinimalSource`）。 -/
def PullRequest.DefaultMinimalSource (c : Developer) (p : PullRequest) (b : Artifact) : Prop :=
  p.change.DefaultMinimalSource c b

/-- PR の見積もりが正確（`Change.EstimateAccurate`）。 -/
def PullRequest.EstimateAccurate (c : Developer) (p : PullRequest) : Prop :=
  p.change.EstimateAccurate c

/-- PR が見積もりを超える（`Change.OverEstimate`）。 -/
def PullRequest.OverEstimate (c : Developer) (p : PullRequest) : Prop :=
  p.change.OverEstimate c

/-- PR の見積もりとの比較は、逸脱の段にある（`Change.admits_estimate`）。本文が超えてよい理由をいつも持つので、
どのPRもこの規則を通り、理由を読むかは見積もりを超えたかで決まる（`PullRequest.deviations`）。 -/
theorem PullRequest.admits_estimate (c : Developer) (p : PullRequest) :
    Admits (NoWorseThan (Artifact.ruleSourceCost c) p.body.estimate p.result) (· = p.body.implementationJustification) :=
  p.change.admits_estimate c

/-- 見積もりが正確で見積もりを超えないPRは、既定路線より費用が大きくならない（程度、`Change.cost_le_default`）。
範囲を変えていれば、既定路線より小さくなることもある。 -/
theorem PullRequest.cost_le_default (c : Developer) (p : PullRequest)
    (hacc : p.EstimateAccurate c) (hover : ¬p.OverEstimate c) :
    ∀ b, p.DefaultMinimalSource c b → NoWorse (Artifact.ruleSourceCost c) p.result b :=
  p.change.cost_le_default c hacc hover

open Classical in
/-- 逸脱。既定路線との差のうち、承認で理由を読まなければならないもの。逸脱の段の規則（範囲・検証・見積もり・ブランチ・写し・作業領域）の、
満たさなかった規則に添えた理由の集まり。検証と適合の検査の確かめない理由は、どちらも確かめない理由として一緒に読む。 -/
noncomputable def PullRequest.deviations (c : Developer) (p : PullRequest) : List Justification :=
  p.body.scope.justification.toList ++
    (p.body.verification.uncovered ++ p.body.conformance.uncovered) ++
    (if p.OverEstimate c then [p.body.implementationJustification] else []) ++
    p.body.branchDeviations.map (·.2) ++
    p.body.copyDeviations.map (·.2) ++
    p.body.workAreaJustification.toList

/-- PR が理由つきの写しを入れれば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem PullRequest.deviations_ne_nil_of_copy (c : Developer) (p : PullRequest) {d : PullRequest.CopyDeviation}
    (hd : d.Introduced p.base p.result) : p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := (p.body.copies d).resolve_left (Classical.not_not.mpr hd)
  have hm : j ∈ p.deviations c := by
    simp only [PullRequest.deviations, List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(d, j), hj, rfl⟩)
  rw [he] at hm
  cases hm

/-- PR が作業領域の外に触れれば、PR の逸脱は空でない。そのため、PR の文書には逸脱の理由の節がある
（`PullRequest.Describes.deviation_mem`）。 -/
theorem PullRequest.deviations_ne_nil_of_outOfZone (c : Developer) (p : PullRequest) (h : p.OutOfWorkArea) :
    p.deviations c ≠ [] := by
  intro he
  obtain ⟨j, hj⟩ := PullRequest.zoneJustification_of_outOfZone h
  have hm : j ∈ p.deviations c := by
    simp [PullRequest.deviations, hj]
  rw [he] at hm
  cases hm

/-! ## Issue の文書と共有する部品

Issue の文書は、PR の文書の部品を借りる。PR の文書の承認者（`Approver.lean`）と種類（`Genre.lean`）を引き込まずに使えるよう、表に置く。 -/

/-- 承認者の問い：Issueは何を求めているのか（Issueの要件一つずつ `Issue.atoms`）。Issue の読者の問いでもある。 -/
def PullRequest.Approver.Question.requested : Topic := ⟨"Issueは何を求めているのか"⟩

/-- 番号で参照する。PRやIssueを `#123` のように番号で参照する言葉遣い。番号はリンクになる。
GitHubは、箇条書きの中の `#123` を、文の途中でも題に展開する。地の文と表の中の `#123` と、明示のリンク `[#123](URL)` は展開しない。
GitHubの上で書くPRの文書に固有の言葉遣いなので、文書の知識（Documentation）の側には置かない。 -/
opaque PullRequest.ReferencesByNumber : Diction → Prop

/-- 展開を使い分ける。箇条書きの中で、題を見せたい番号だけを `#123` と書いて展開させ、
文の途中で触れる番号は明示のリンク `[#123](URL)` にして展開させない言葉遣い。文の途中で題が展開されると、文が読めなくなるため。 -/
opaque PullRequest.ChoosesExpansion : Diction → Prop

/-- 番号に中身を添える。展開されない番号（表・地の文・明示のリンク）の横に、言葉で中身を書く言葉遣い。 -/
opaque PullRequest.AnnotatesNumbers : Diction → Prop

/-- 番号の中身が見える。番号で参照する節は、箇条書きで展開を使い分けるか、番号に中身を添える。
展開された題か、添えた言葉で、読者は番号が何を指すかを、リンクをたどらずに知る。 -/
def PullRequest.NumbersShown (s : Style) : Prop :=
  PullRequest.ReferencesByNumber s.diction →
    (s.format.Bulleted ∧ PullRequest.ChoosesExpansion s.diction) ∨ PullRequest.AnnotatesNumbers s.diction

/-! ## 破棄の PR

ブランチを、分かれ元へ取り込まずに閉じる PR。取り込まないので、ファイルの変更・検証・見積もりを持たず、破棄の理由を持つ。
承認者と文書の種類は `Discard.lean` に置く。 -/

/-- 破棄の PR。出し元のブランチを、入れ先へ取り込まずに閉じることを提案する。 -/
structure DiscardPullRequest where
  source : String        -- 出し元のブランチ（閉じるブランチ）
  target : String        -- 入れ先のブランチ（出し元の分かれ元）
  reason : Justification -- 破棄の理由
  branchDeviations : List (PullRequest.BranchDeviation × Justification)  -- ブランチの逸脱と、その理由（閉じない役割のブランチを閉じるなど）

/-- 破棄の PR の承認。人間が、破棄を受け入れる判断。 -/
opaque DiscardPullRequest.Approval : DiscardPullRequest → Type

/-! ## 親の PR

親 Issue に応えて、子の PR を集めたブランチを入れる PR。承認者と文書の種類は `Parent.lean` に置く。 -/

/-- 親の PR。親 Issue に応えて、子の PR を集めたブランチを、入れ先（分かれ元）に入れる。応える Issue は、ブランチではなく親の PR が持つ。
ブランチは Issue に依存しないため。
出し元のブランチは、名前で指す。子と承認された PR の表・取り込んだ要件を外さない・衝突の解消・正しさは、
名前で引いたブランチについて成り立つことを、決まりとして求める（`ParentPullRequest.Fits`、`Repository.Sourced`）。
いつもの PR の作った時点の成果物が、入れ先との一致を決まり（`Repository.Based`）として求めるのと並ぶ。 -/
structure ParentPullRequest where
  issue : Issue                                      -- 応える親 Issue
  source : String                                    -- 出し元のブランチ（子の PR を集めたブランチ）。名前で指す
  target : String                                    -- 入れ先のブランチ
  covered : issue.Covered                            -- 子が親の要件を覆う
  leftovers : List Issue                             -- 取りこぼしの行き先（振り返りで見つかったものを引き受ける Issue）
  ci : PullRequest.CI                                -- CI結果（親のブランチを上へ入れる前の検査）
  branchDeviations : List (PullRequest.BranchDeviation × Justification)  -- ブランチの逸脱と、その理由

/-- 親の PR が引き受ける、子の成果をまとめて取り込む作業。 -/
def ParentPullRequest.task (p : ParentPullRequest) : Task := p.issue.task

/-- 親の PR の承認。人間が、親の PR を受け入れる判断。 -/
opaque ParentPullRequest.Approval : ParentPullRequest → Type

/-- 承認された親の PR。入れ先のブランチの履歴は、これを持つので、応えた親 Issue が分かる。 -/
abbrev ParentPullRequest.Approved := (p : ParentPullRequest) × ParentPullRequest.Approval p

/-! ## 選言としての PR -/

/-- PR。leaf の Issue に応えるいつもの PR か、親の Issue に応える親の PR か、ブランチを閉じる破棄の PR のどれか。
文書の種類と承認者の問いも、どの PR かで場合分けして定める。 -/
inductive AnyPullRequest where
  | leaf (p : PullRequest)            -- いつもの PR：ファイルの変更・見積もり・検証を持つ
  | parent (p : ParentPullRequest)    -- 親の PR：子と承認された PR の表と、取りこぼしの行き先を持つ
  | discard (p : DiscardPullRequest)  -- 破棄の PR：破棄の理由を持つ

/-- CI結果。いつもの PR と親の PR は、取り込むので CI結果を持つ。破棄の PR は何も取り込まないので持たない。 -/
def AnyPullRequest.ci? : AnyPullRequest → Option PullRequest.CI
  | .leaf p => some p.ci
  | .parent p => some p.ci
  | .discard _ => none

/-- 応える Issue。破棄の PR は、Issue に応えない。 -/
def AnyPullRequest.issue? : AnyPullRequest → Option Issue
  | .leaf p => some p.issue
  | .parent p => some p.issue
  | .discard _ => none

/-- PR が引き受ける Task。ブランチを破棄する PR には、応える Issue も引き受ける Task もない。 -/
def AnyPullRequest.task? (p : AnyPullRequest) : Option Task :=
  p.issue?.map Issue.task

/-- 出し元のブランチ -/
def AnyPullRequest.source : AnyPullRequest → String
  | .leaf p => p.source
  | .parent p => p.source
  | .discard p => p.source

/-- 入れ先のブランチ -/
def AnyPullRequest.target : AnyPullRequest → String
  | .leaf p => p.target
  | .parent p => p.target
  | .discard p => p.target

/-- 提案。いつもの PR と親の PR は取り込みを、破棄の PR は破棄を提案する。 -/
def AnyPullRequest.proposal : AnyPullRequest → PullRequest.Proposal
  | .leaf _ | .parent _ => .integrate
  | .discard _ => .discard

/-- 承認。どの PR かで場合分けする。 -/
def AnyPullRequest.Approval : AnyPullRequest → Type
  | .leaf p => PullRequest.Approval p
  | .parent p => ParentPullRequest.Approval p
  | .discard p => DiscardPullRequest.Approval p

/-- 承認された PR -/
abbrev AnyPullRequest.Approved := (p : AnyPullRequest) × AnyPullRequest.Approval p

/-- ブランチの逸脱と、その理由。どの PR も、自分が運ぶブランチの逸脱の理由を持つ。 -/
def AnyPullRequest.branchDeviations : AnyPullRequest → List (PullRequest.BranchDeviation × Justification)
  | .leaf p => p.body.branchDeviations
  | .parent p => p.branchDeviations
  | .discard p => p.branchDeviations

end Knowledge.Development
