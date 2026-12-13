/-! # 制約のモデル

制約は、外から来る、システムに対する選べない条件。ユースケースと並ぶ断面の基礎である。 -/

namespace Knowledge.Development

/-- 制約。外から来る、システムに対する選べない条件（「ISMS を満たす」「一人で開発する」など）。外の言葉で書かれ、
このリポジトリの言葉には、そこから来る要件（`Requirement.Basis.constraint`）が落とす。 -/
opaque Constraint : Type

/-- 制約の出所。制約が来る、リポジトリの外のもの（規格・法令・契約・組織の方針など）。 -/
opaque Constraint.Origin : Type

/-- 制約の出所（「ISMS を満たす」なら ISMS）。一つの制約が、いくつもの出所から来てもよい（ISMS と社内規程など）。 -/
opaque Constraint.origins : Constraint → List Constraint.Origin

end Knowledge.Development
