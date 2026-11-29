import Knowledge.Development.Artifact.Model

/-! # Issueのモデル -/

namespace Knowledge.Development

/-- Issue -/
structure Issue where
  changeRequest : Artifact.ChangeRequest  -- 変更要件

/-- Issue が提案する要件。変更要件の提案する要件。PR で取り込まれるまでは、提案された状態にある。 -/
def Issue.requirements (i : Issue) : List Requirement :=
  i.changeRequest.proposed

end Knowledge.Development
