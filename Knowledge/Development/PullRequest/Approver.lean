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
def PullRequest.Topic.summary : Topic := ⟨"このPRは何をするのか"⟩

/-- 承認するか（PRそのもの） -/
def PullRequest.Topic.approval : Topic := ⟨"承認するか"⟩

/-- 何を変えるのか（`scope` の変更要件） -/
def PullRequest.Topic.scope : Topic := ⟨"何を変えるのか"⟩

/-- 実装をどう変えたか（`base` から `implementations` への差） -/
def PullRequest.Topic.change : Topic := ⟨"実装をどう変えたか"⟩

/-- 費用はどれくらいと見積もったか（`estimate`）。実装の理由が要るかどうかの基準。水増しを確かめられるよう、いつも問う。 -/
def PullRequest.Topic.estimate : Topic := ⟨"費用はどれくらいと見積もったか"⟩

/-- 何を確かめたか（`verification` の確かめた部分） -/
def PullRequest.Topic.verification : Topic := ⟨"何を確かめたか"⟩

/-- なぜ外れてよいのか（範囲を変えた理由、確かめない理由、見積もりを超えたときの実装の理由） -/
def PullRequest.Topic.deviation : Topic := ⟨"なぜ外れてよいのか"⟩

/-! ## PRの部分

承認者が読まなければならない、PRの部分。 -/

/-- PRの部分。文書で伝える事柄のもとになる。逸脱の理由は一つずつ伝えるので、理由ごとに分ける。 -/
inductive PullRequest.Part where
  | title                         -- タイトル
  | approval                      -- 承認を求めること
  | scope                         -- 範囲の変更要件
  | change                        -- 実装の変更（作った時点の成果物から変更後の実装への差）
  | estimate                      -- 見積もり
  | verification                  -- 検証の確かめた部分
  | deviation (j : Justification)  -- 逸脱の理由一つ

/-- 部分の話題 -/
def PullRequest.Part.topic : PullRequest.Part → Topic
  | .title => PullRequest.Topic.summary
  | .approval => PullRequest.Topic.approval
  | .scope => PullRequest.Topic.scope
  | .change => PullRequest.Topic.change
  | .estimate => PullRequest.Topic.estimate
  | .verification => PullRequest.Topic.verification
  | .deviation _ => PullRequest.Topic.deviation

/-- 伝えるべき部分。逸脱は、承認で理由を読まなければならないものをすべて含む。 -/
noncomputable def PullRequest.parts (c : CognitiveCost) (p : PullRequest) : List PullRequest.Part :=
  [.title, .approval, .scope, .change, .estimate, .verification] ++ (p.deviations c).map .deviation

/-! ## 承認者 -/

/-- 承認するかを判断する目的。PRの伝えるべき部分の話題に、答えが要る。
逸脱があれば「外れてよい理由」が加わるので、PRに依存する。 -/
noncomputable def PullRequest.approval (c : CognitiveCost) (p : PullRequest) : Purpose where
  needs t := ∃ x ∈ p.parts c, x.topic = t

/-- 承認者。PRの文書の読者の役割で、承認するかを判断する。 -/
noncomputable def PullRequest.approver (c : CognitiveCost) (p : PullRequest) : Role :=
  ⟨[PullRequest.approval c p], by simp⟩

end Knowledge.Development
