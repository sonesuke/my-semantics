import Knowledge.Development.PullRequest.Model
import Knowledge.Documentation.Model

/-! # PRの承認者

PRの文書の読者の側。PRの文書の読者は承認者で、承認するかを判断する。承認者が答えを知りたい問いと、
読まなければならないPRの部分を定める。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.Documentation

/-! ## 承認者の問い

承認者が答えを知りたい問い（話題）。PRのフィールドから立てる。 -/

/-- このPRは何をするのか（`title`） -/
def PullRequest.Approver.Question.summary : Topic := ⟨"このPRは何をするのか"⟩

/-- 承認するか（PRそのもの） -/
def PullRequest.Approver.Question.approval : Topic := ⟨"承認するか"⟩

/-- そのうち、このPRが引き受けたのは何か（Issueの要件のうち、`scope` の変更要件にもあるもの） -/
def PullRequest.Approver.Question.covered : Topic := ⟨"そのうち、このPRが引き受けたのは何か"⟩

/-- 引き受けなかったのは何か（Issueにあるが、`scope` の変更要件にないもの）。引き受けない理由は「なぜ範囲を変えてよいのか」で問う。 -/
def PullRequest.Approver.Question.uncovered : Topic := ⟨"引き受けなかったのは何か"⟩

/-- Issueにないのに、このPRが足したのは何か（`scope` の変更要件のうち、Issueにないもの）。足した理由は「なぜ範囲を変えてよいのか」で問う。 -/
def PullRequest.Approver.Question.added : Topic := ⟨"Issueにないのに、このPRが足したのは何か"⟩

/-- 実装をどう変えたか（`base` から `files` への差。ドキュメント・ソース・それ以外の変更） -/
def PullRequest.Approver.Question.change : Topic := ⟨"実装をどう変えたか"⟩

/-- 費用はどれくらいと見積もったか（`estimate`）。開発者たちがこれから読むルールとソースの費用の、既定路線での見積もり。
実装の理由が要るかどうかの基準になる。開発者たちの費用を守るため、水増しを確かめられるよう、いつも問う。 -/
def PullRequest.Approver.Question.estimate : Topic := ⟨"費用はどれくらいと見積もったか"⟩

/-- 動作を保証するために、何を確かめないといけないのか（`verification` と `conformance` の範囲：変更後の要件・変えた振る舞いに対応する検査設計の項目・設計ルール） -/
def PullRequest.Approver.Question.verificationScope : Topic := ⟨"動作を保証するために、何を確かめないといけないのか"⟩

/-- 実際に確かめたのは何か（`verification` と `conformance` の確かめた部分） -/
def PullRequest.Approver.Question.verified : Topic := ⟨"実際に確かめたのは何か"⟩

/-- 何を確かめなかったのか（`verification` と `conformance` の確かめない部分）。確かめない理由は「なぜ確かめなくてよいのか」で問う。 -/
def PullRequest.Approver.Question.unverified : Topic := ⟨"何を確かめなかったのか"⟩

/-- なぜ範囲を変えてよいのか。引き受けなかったものや足したものがあるときの理由。 -/
def PullRequest.Approver.Question.rescopeReason : Topic := ⟨"なぜ範囲を変えてよいのか"⟩

/-- なぜ確かめなくてよいのか。確かめなかったものごとの理由。 -/
def PullRequest.Approver.Question.unverifiedReason : Topic := ⟨"なぜ確かめなくてよいのか"⟩

/-- なぜ見積もりを超えてよいのか。開発者たちが読むルールとソースの費用が、見積もりを超えたときの理由。 -/
def PullRequest.Approver.Question.overrunReason : Topic := ⟨"なぜ見積もりを超えてよいのか"⟩

/-- なぜブランチの決まりから外れてよいのか。ブランチの逸脱（`PullRequest.BranchDeviation`）ごとの理由。 -/
def PullRequest.Approver.Question.branchDeviationReason : Topic := ⟨"なぜブランチの決まりから外れてよいのか"⟩

/-- なぜ写しを置いてよいのか。PR が入れた理由つきの写し（`PullRequest.CopyDeviation`）ごとの、その時点の理由。 -/
def PullRequest.Approver.Question.copyReason : Topic := ⟨"なぜ写しを置いてよいのか"⟩

/-- なぜ作業領域の外に触れてよいのか。PR が Issue の作業領域の外に触れた（`PullRequest.OutOfWorkArea`）ときの理由。 -/
def PullRequest.Approver.Question.workAreaReason : Topic := ⟨"なぜ作業領域の外に触れてよいのか"⟩

/-! ## PRの部分

承認者が読まなければならない、PRの部分。 -/

/-- PRの部分。承認者が読まなければならないものの単位で、文書で伝える事柄のもとになる。
外れてよい理由は一つずつ読むので、理由ごとに、どの外れ方の理由かを分けて持つ。 -/
inductive PullRequest.Approver.Part where
  | title                         -- タイトル
  | approval                      -- 承認を求めること
  | requested (ps : List Proposition)  -- Issueの要件一つずつ
  | covered (ps : List Proposition)    -- 範囲のうち、引き受けた要件
  | uncovered (ps : List Proposition)  -- 範囲のうち、引き受けなかった要件
  | added (ps : List Proposition)      -- 範囲のうち、Issueになく足した要件
  | change                        -- ファイルの変更（作った時点の成果物から変更後のファイルへの差）
  | estimate                      -- 見積もり
  | verificationScope             -- 確かめないといけない範囲（変更後の要件・変えた振る舞いに対応する検査設計の項目・設計ルール）
  | verified                      -- 確かめた部分
  | unverified                    -- 確かめない部分
  | rescopeReason (j : Justification)     -- 範囲を変えた理由
  | unverifiedReason (j : Justification)  -- 確かめない理由一つ
  | overrunReason (j : Justification)     -- 見積もりを超えた理由
  | branchDeviationReason (d : PullRequest.BranchDeviation) (j : Justification)  -- ブランチの逸脱の理由
  | copyReason (d : PullRequest.CopyDeviation) (j : Justification)                -- 写しの逸脱の、その時点の理由
  | workAreaReason (j : Justification)                                                -- 作業領域の外に触れた理由

/-- 部分の話題。その部分を述べる事柄が答える、承認者の問い。 -/
def PullRequest.Approver.Part.topic : PullRequest.Approver.Part → Topic
  | .title => PullRequest.Approver.Question.summary
  | .approval => PullRequest.Approver.Question.approval
  | .requested _ => PullRequest.Approver.Question.requested
  | .covered _ => PullRequest.Approver.Question.covered
  | .uncovered _ => PullRequest.Approver.Question.uncovered
  | .added _ => PullRequest.Approver.Question.added
  | .change => PullRequest.Approver.Question.change
  | .estimate => PullRequest.Approver.Question.estimate
  | .verificationScope => PullRequest.Approver.Question.verificationScope
  | .verified => PullRequest.Approver.Question.verified
  | .unverified => PullRequest.Approver.Question.unverified
  | .rescopeReason _ => PullRequest.Approver.Question.rescopeReason
  | .unverifiedReason _ => PullRequest.Approver.Question.unverifiedReason
  | .overrunReason _ => PullRequest.Approver.Question.overrunReason
  | .branchDeviationReason _ _ => PullRequest.Approver.Question.branchDeviationReason
  | .copyReason _ _ => PullRequest.Approver.Question.copyReason
  | .workAreaReason _ => PullRequest.Approver.Question.workAreaReason

open Classical in
/-- 承認者が読まなければならない部分。引き受けなかった部分・足した部分・確かめない部分がなくても、ないことを伝える。
範囲の部分は、要件一つ（葉の命題）ずつの並びを持ち、範囲の表の行になる。並びが空でも、部分はある。
外れてよい理由は、承認で読まなければならないもの（`PullRequest.deviations`）をすべて、どの外れ方の理由かを分けて含む。 -/
noncomputable def PullRequest.Approver.parts (c : Developer) (p : PullRequest) : List PullRequest.Approver.Part :=
  [.title, .approval, .requested p.issue.atoms, .covered p.coveredAtoms, .uncovered p.uncoveredAtoms,
    .added p.addedAtoms, .change, .estimate,
    .verificationScope, .verified, .unverified] ++
    p.body.scope.justification.toList.map .rescopeReason ++
    (p.body.verification.uncovered ++ p.body.conformance.uncovered).map .unverifiedReason ++
    (if p.OverEstimate c then [.overrunReason p.body.implementationJustification] else []) ++
    p.body.branchDeviations.map (fun x => .branchDeviationReason x.1 x.2) ++
    p.body.copyDeviations.map (fun x => .copyReason x.1 x.2) ++
    p.body.workAreaJustification.toList.map .workAreaReason

/-! ## 承認者 -/

/-- 承認するかを判断する目的。PRの伝えるべき部分の話題に、答えが要る。
外れ方があれば、その理由の問いが加わるので、PRに依存する。 -/
noncomputable def PullRequest.Approver.purpose (c : Developer) (p : PullRequest) : Purpose where
  needs t := ∃ x ∈ PullRequest.Approver.parts c p, x.topic = t

/-- 承認者。PRの文書の読者の役割で、承認するかを判断する。これからソースを読む開発者 `c` のゲートキーパーで、
この変更を入れても開発者たちの読む費用が不当に増えないかを、開発者たちに代わって判断する。 -/
noncomputable def PullRequest.approver (c : Developer) (p : PullRequest) : Role :=
  ⟨[PullRequest.Approver.purpose c p], by simp⟩

/-- 承認者として読む。役割が承認者で、読む前の頭の中のモデルが、作った時点の成果物のルールを覚えた開発者のモデルである。
承認者も開発者の一人で、リポジトリのルールを知った上で PR の文書を読む。 -/
noncomputable def PullRequest.ReadsAsApprover (R : Reader) (c : Developer) (p : PullRequest) : Prop :=
  R.role = PullRequest.approver c p ∧ R.initial = c.learned p.base.spec.rules

/-- 承認の費用。承認者が PR の文書を読む費用。逸脱の理由を読む費用は、文書の中の逸脱の理由の節を読む費用として表れる。 -/
noncomputable def PullRequest.approvalCost (R : Reader) (d : Document) : Nat :=
  R.totalCost d

/-! ## ROI

承認する価値があるか。リポジトリの費用の減りを、承認の費用で割ったもの。 -/

/-- ROI。承認者が一度払う費用に対して、開発者たちが読むたびに減る費用を比べる。
分子は、PRの価値 1 と、見積もりより減った開発者の費用の `reads` 回分の和。分母は承認の費用。
価値を 1 に固定するのは、動かせると差の項を好きなだけ希薄にできるため。 -/
noncomputable def PullRequest.roi (c : Developer) (reads : Nat) (R : Reader) (d : Document) (p : PullRequest) : Rat :=
  let resultCost := p.result.ruleSourceCost c
  ((1 : Int) + reads * ((p.body.estimate : Int) - resultCost) : Int) / (PullRequest.approvalCost R d : Rat)

/-- 節が一つでもある文書は、承認の費用が正である。 -/
theorem PullRequest.approvalCost_pos (R : Reader) {d : Document} (h : d.sections ≠ []) :
    0 < PullRequest.approvalCost R d :=
  R.totalCost_pos h

/-- 見積もりを超えないPRは、ROIが正になる。 -/
theorem PullRequest.roi_pos (c : Developer) (reads : Nat) (R : Reader) {d : Document} (p : PullRequest)
    (h : ¬p.OverEstimate c) (hd : d.sections ≠ []) : 0 < p.roi c reads R d := by
  have hle : p.result.ruleSourceCost c ≤ p.body.estimate := Classical.not_not.mp h
  have hnum : (0 : Int) < 1 + reads * ((p.body.estimate : Int) - p.result.ruleSourceCost c) := by
    have : (0 : Int) ≤ (p.body.estimate : Int) - p.result.ruleSourceCost c := by omega
    have := Int.mul_nonneg (Int.natCast_nonneg reads) this
    omega
  have hden : (0 : Rat) < (PullRequest.approvalCost R d : Rat) := by
    exact_mod_cast PullRequest.approvalCost_pos R hd
  simp only [PullRequest.roi]
  rw [Rat.lt_div_iff hden, Rat.zero_mul]
  exact_mod_cast hnum

end Knowledge.Development
