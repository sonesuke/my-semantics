import Knowledge.Development.Justification.Deviation
import Knowledge.Documentation.Reader.Role.Model

/-! # PRの承認者

PRの文書の読者の側。PRの文書の読者は承認者で、承認するかを判断する。承認者が答えを知りたい問いと、
読まなければならないPRの部分を定める。 -/

namespace Knowledge.Development

open Knowledge.Documentation

/-! ## 承認者の問い

承認者が答えを知りたい問い（話題）。PRのフィールドから立てる。 -/

/-- このPRは何をするのか（`title`） -/
def PullRequest.Approver.Question.summary : Topic := ⟨"このPRは何をするのか"⟩

/-- 承認するか（PRそのもの） -/
def PullRequest.Approver.Question.approval : Topic := ⟨"承認するか"⟩

/-- 何を変えるのか（`scope` の変更要件） -/
def PullRequest.Approver.Question.scope : Topic := ⟨"何を変えるのか"⟩

/-- 実装をどう変えたか（`base` から `implementations` への差） -/
def PullRequest.Approver.Question.change : Topic := ⟨"実装をどう変えたか"⟩

/-- 費用はどれくらいと見積もったか（`estimate`）。実装の理由が要るかどうかの基準。水増しを確かめられるよう、いつも問う。 -/
def PullRequest.Approver.Question.estimate : Topic := ⟨"費用はどれくらいと見積もったか"⟩

/-- 動作を保証するために、何を確かめないといけないのか（`verification` の範囲：変更後のすべての振る舞いとルール） -/
def PullRequest.Approver.Question.verificationScope : Topic := ⟨"動作を保証するために、何を確かめないといけないのか"⟩

/-- 実際に確かめたのは何か（`verification` の確かめた部分） -/
def PullRequest.Approver.Question.verified : Topic := ⟨"実際に確かめたのは何か"⟩

/-- 何を確かめなかったのか（`verification` の確かめない部分）。確かめない理由は「なぜ外れてよいのか」で問う。 -/
def PullRequest.Approver.Question.unverified : Topic := ⟨"何を確かめなかったのか"⟩

/-- なぜ外れてよいのか（範囲を変えた理由、確かめない理由、見積もりを超えたときの実装の理由） -/
def PullRequest.Approver.Question.deviation : Topic := ⟨"なぜ外れてよいのか"⟩

/-! ## PRの部分

承認者が読まなければならない、PRの部分。 -/

/-- PRの部分。承認者が読まなければならないものの単位で、文書で伝える事柄のもとになる。逸脱の理由は一つずつ読むので、理由ごとに分ける。 -/
inductive PullRequest.Approver.Part where
  | title                         -- タイトル
  | approval                      -- 承認を求めること
  | scope                         -- 範囲の変更要件
  | change                        -- 実装の変更（作った時点の成果物から変更後の実装への差）
  | estimate                      -- 見積もり
  | verificationScope             -- 確かめないといけない範囲（変更後のすべての振る舞いとルール）
  | verified                      -- 確かめた部分
  | unverified                    -- 確かめない部分
  | deviation (j : Justification)  -- 逸脱の理由一つ

/-- 部分の話題。その部分を述べる事柄が答える、承認者の問い。 -/
def PullRequest.Approver.Part.topic : PullRequest.Approver.Part → Topic
  | .title => PullRequest.Approver.Question.summary
  | .approval => PullRequest.Approver.Question.approval
  | .scope => PullRequest.Approver.Question.scope
  | .change => PullRequest.Approver.Question.change
  | .estimate => PullRequest.Approver.Question.estimate
  | .verificationScope => PullRequest.Approver.Question.verificationScope
  | .verified => PullRequest.Approver.Question.verified
  | .unverified => PullRequest.Approver.Question.unverified
  | .deviation _ => PullRequest.Approver.Question.deviation

/-- 承認者が読まなければならない部分。確かめない部分がなくても、ないことを伝える。逸脱は、承認で理由を読まなければならないものをすべて含む。 -/
noncomputable def PullRequest.Approver.parts (c : CognitiveCost) (p : PullRequest) : List PullRequest.Approver.Part :=
  [.title, .approval, .scope, .change, .estimate, .verificationScope, .verified, .unverified] ++ (p.deviations c).map .deviation

/-! ## 承認者 -/

/-- 承認するかを判断する目的。PRの伝えるべき部分の話題に、答えが要る。
逸脱があれば「外れてよい理由」が加わるので、PRに依存する。 -/
noncomputable def PullRequest.Approver.purpose (c : CognitiveCost) (p : PullRequest) : Purpose where
  needs t := ∃ x ∈ PullRequest.Approver.parts c p, x.topic = t

/-- 承認者。PRの文書の読者の役割で、承認するかを判断する。 -/
noncomputable def PullRequest.approver (c : CognitiveCost) (p : PullRequest) : Role :=
  ⟨[PullRequest.Approver.purpose c p], by simp⟩

end Knowledge.Development
