/-! # 理由のモデル -/

namespace Knowledge.Discipline

/-- 理由。規則を満たさないことが、なぜ妥当かを述べる。逸脱の段（`Admits`）で、満たさない規則に添える。
Issueでは、なぜその変更を求めるか（要求の価値）を述べ、PRの既定路線を定める。
PRでは、既定路線との差がなぜ妥当かを述べる。 -/
opaque Justification : Type

/-- 理由が妥当である。人が判定する。機械が判定できる形にはしていないので、`DecidablePred` のインスタンスを持たない。
`Admits` は理由を持つことまでを言い、理由が妥当かは、これとして別に問う。 -/
opaque Justification.Sound : Justification → Prop

end Knowledge.Discipline
