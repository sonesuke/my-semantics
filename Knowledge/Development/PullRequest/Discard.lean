import Knowledge.Development.PullRequest.Genre

/-! # 破棄の PR

ブランチを、分かれ元へ取り込まずに閉じる PR。取り込まないので、ファイルの変更・検証・見積もりを持たず、破棄の理由を持つ。
閉じるときも PR を伴わせるのは、捨てる判断にも、理由と読む人を要るようにするため。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.Documentation

/-- 破棄の PR。出し元のブランチを、入れ先へ取り込まずに閉じることを提案する。 -/
structure DiscardPullRequest where
  source : String        -- 出し元のブランチ（閉じるブランチ）
  target : String        -- 入れ先のブランチ（出し元の分かれ元）
  reason : Justification -- 破棄の理由
  branchDeviations : List (PullRequest.BranchDeviation × Justification)  -- ブランチの逸脱と、その理由（閉じない役割のブランチを閉じるなど）

/-- 破棄の PR の承認。人間が、破棄を受け入れる判断。 -/
opaque DiscardPullRequest.Approval : DiscardPullRequest → Type

/-! ## 破棄の PR の承認者 -/

/-- なぜ破棄してよいのか（`reason`） -/
def DiscardPullRequest.Approver.Question.reason : Topic := ⟨"なぜ破棄してよいのか"⟩

/-- 破棄の PR の承認者の目的。要約・判断してほしいことと、破棄の理由に答えが要る。
ブランチの逸脱があれば、その理由の問いが加わる。 -/
def DiscardPullRequest.Approver.purpose (p : DiscardPullRequest) : Purpose where
  needs t := t = PullRequest.Approver.Question.summary ∨ t = PullRequest.Approver.Question.approval ∨
    t = DiscardPullRequest.Approver.Question.reason ∨
    (p.branchDeviations ≠ [] ∧ t = PullRequest.Approver.Question.branchDeviationReason)

/-- 破棄の PR の承認者。 -/
def DiscardPullRequest.approver (p : DiscardPullRequest) : Role :=
  ⟨[DiscardPullRequest.Approver.purpose p], by simp⟩

/-! ## 破棄の PR の文書の種類 -/

/-- 破棄の理由。なぜ取り込まずに閉じてよいかを、一つずつ箇条書きで示す。 -/
def DiscardPullRequest.Move.reason : Move where
  name := "破棄の理由"
  answers t := t = DiscardPullRequest.Approver.Question.reason
  style s := s.format.Bulleted

/-- 破棄の PR の文書の種類。要約・判断してほしいこと・破棄の理由の順に並べる。ブランチの逸脱があれば、逸脱の理由を最後に置く。 -/
def DiscardPullRequest.genre : Genre where
  moves := [PullRequest.Move.summary, PullRequest.Move.decision, DiscardPullRequest.Move.reason,
    PullRequest.Move.deviation]
  style ss := Diction.NoRephrasing (ss.map (·.diction))

/-- 検算。破棄の PR の文書は、要約・判断してほしいこと・破棄の理由の順に並ぶ。 -/
example (ss : List Section) (h : ss.map (·.heading) = ["要約", "判断してほしいこと", "破棄の理由"]) :
    (⟨DiscardPullRequest.genre, ss⟩ : Document).Ordered := by
  simp only [Document.Ordered, DiscardPullRequest.genre, h]; decide

end Knowledge.Development
