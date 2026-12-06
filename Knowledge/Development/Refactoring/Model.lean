import Knowledge.Development.Deviation.Model

/-! # リファクタリング

費用を下げる仕事は、二つに分かれる。要求の PR は、変更の周り（Issue の区域の中）を整える。リファクタリングは、変更と関係ない場所まで含めて、
区域のソースを組み替える。リファクタリングの Issue（`Issue.Kind.refactoring`）は、なぜ（区域の読む費用が高いこと）と区域を持ち、
変更要件を持たない。

| | 縛り | 終わったか |
| --- | --- | --- |
| 段 | 条件（`Accepts`） | 程度（`NoWorse`） |
| 中身 | 要件・振る舞い・ルールを変えない（`PullRequest.Keeps`） | 区域のソースの費用が、変更前より大きくない |

ルールの変更は、リファクタリングに含めない。ルールを変えると、覚える費用もソースを読む費用も変わり、ソースの組み替えとは別の判断になるため。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts NoWorse)

open Knowledge.InformationArchitecture (Map)

/-- 区域の費用が大きくない（リファクタリングの終わったか）。変更後の成果物の区域のソースの費用が、作った時点の成果物より大きくない。
程度の段に置き、線を引かない。費用は開発者で決まるので、開発者 `c` を取る。 -/
def PullRequest.ZoneNoWorse (c : Developer) (p : PullRequest) : Prop :=
  NoWorse (Artifact.zoneSourceCost c p.issue.zone) p.result p.base

/-- リファクタリングする。リファクタリングの Issue に応え、解決し（縛り：変えず、正しく、ルールに適合する）、区域の費用が大きくない。
解決（`PullRequest.Resolves`）は条件の段だけで決まり、リポジトリが Issue を解決済みとするのに使う。区域の費用は程度なので、
解決の判断には入れず、ここで添える。 -/
def PullRequest.Refactors (c : Developer) (p : PullRequest) : Prop :=
  p.issue.Refactoring ∧ p.Resolves ∧ p.ZoneNoWorse c

/-- リファクタリングする PR は、変えない（縛り）。 -/
theorem PullRequest.Refactors.keeps {c : Developer} {p : PullRequest} (h : p.Refactors c) : p.Keeps :=
  ((p.resolves_iff_of_refactoring h.1).mp h.2.1).1

/-- 縛りを破った PR は、リファクタリングの Issue を解決しない（条件の段：理由を書いても通らない）。 -/
theorem PullRequest.not_resolves_of_not_keeps {p : PullRequest} (h : p.issue.Refactoring) (hk : ¬p.Keeps) :
    ¬p.Resolves :=
  fun hr => hk ((p.resolves_iff_of_refactoring h).mp hr).1

/-! ## 土台

リファクタリングは、要求の PR をやりやすくする土台である。ソースの費用は区域の中と外の和に分かれ（`Artifact.sourceCost_split`）、
要求の PR の既定路線は区域の外を作った時点のままにするので、区域の外の費用を下げられるのは、リファクタリングだけである。

- リファクタリングの区域が要求の Issue の区域に含まれるなら、要求の PR の既定路線は変わらない（要求の PR でもできたことだから）。
- 土台になるのは、要求の Issue の区域の外の費用を下げた分である。 -/

/-- リファクタリングの PR が解決すれば、変更後の成果物の要件・振る舞い・ルールは、作った時点の成果物と同じ。 -/
theorem PullRequest.keeps_of_refactoring {r : PullRequest} (hr : r.issue.Refactoring) (hres : r.Resolves) :
    r.Keeps :=
  ((r.resolves_iff_of_refactoring hr).mp hres).1

/-- 区域の外で一致し、要件・振る舞い・ルールが同じ二つの断面から始めれば、同じ Issue の既定路線は同じである。 -/
theorem PullRequest.defaultMinimalSource_iff_of_sameOutside {c : Developer} {p p' : PullRequest}
    (hi : p'.issue = p.issue) (hq : p'.base.requirements = p.base.requirements)
    (hv : p'.base.behaviors = p.base.behaviors) (hu : p'.base.rules = p.base.rules)
    (ho : Artifact.SameOutside p.issue.zone p.base p'.base) (b : Artifact) :
    p.DefaultMinimalSource c b ↔ p'.DefaultMinimalSource c b := by
  have ho' : Artifact.SameOutside p.issue.zone p'.base p.base := Map.Zone.SameOutside.symm ho
  have hz : ∀ x, Artifact.SameOutside p.issue.zone p.base x ↔ Artifact.SameOutside p.issue.zone p'.base x :=
    fun x => ⟨fun h => Map.Zone.SameOutside.trans ho' h, fun h => Map.Zone.SameOutside.trans ho h⟩
  simp only [PullRequest.DefaultMinimalSource, Artifact.MinimalSource, hi, hq, hv, hu, hz]

/-- リファクタリングの区域が要求の Issue の区域に含まれ、リファクタリングの PR が自分の区域の外に触れずに解決すれば、
その上での要求の PR の既定路線は、リファクタリングがなかった場合と変わらない。リファクタリングが変えたのは、要求の Issue の区域の中だけで、
そこは要求の PR でも整えられたから。 -/
theorem PullRequest.defaultMinimalSource_iff_of_sub {c : Developer} {r p p' : PullRequest}
    (hr : r.issue.Refactoring) (hres : r.Resolves) (hz : ¬r.OutOfZone) (hsub : r.issue.zone.Sub p.issue.zone)
    (hb : r.base = p.base) (ha : r.result = p'.base) (hi : p'.issue = p.issue) (b : Artifact) :
    p.DefaultMinimalSource c b ↔ p'.DefaultMinimalSource c b := by
  have hk : r.result.requirements = r.base.requirements ∧ r.result.behaviors = r.base.behaviors ∧
      r.result.rules = r.base.rules := PullRequest.keeps_of_refactoring hr hres
  rw [hb, ha] at hk
  have ho : Artifact.SameOutside r.issue.zone r.base r.result := Classical.not_not.mp hz
  rw [hb, ha] at ho
  exact PullRequest.defaultMinimalSource_iff_of_sameOutside hi hk.1 hk.2.1 hk.2.2 (Map.Zone.SameOutside.mono hsub ho) b

/-- リファクタリングが土台になる。リファクタリングの PR が解決し、要求の Issue の区域の外のソースの費用を下げたとする（`hout`）。
要求の PR の、リファクタリングがなかった場合の既定路線 `b` の区域の中の組み替えが、リファクタリングの後の断面にも載せ替えられるなら
（`hcarry`：区域の外がリファクタリングの後のままで、要件・振る舞い・ルールが `b` と同じで正しくルールに適合し、区域の中の費用が `b` より大きくないものがある）、
リファクタリングの後の既定路線の費用は、`b` より大きくならない（程度）。
載せ替えられることを仮定に置くのは、正しさが区域の中と外のコードの協調で決まり、区域の外を組み替えると、区域の中の組み替えがそのまま正しいとは限らないため。 -/
theorem PullRequest.default_cost_le_of_refactoring {c : Developer} {r p p' : PullRequest}
    (hr : r.issue.Refactoring) (hres : r.Resolves) (hb : r.base = p.base) (ha : r.result = p'.base)
    (hi : p'.issue = p.issue) {b : Artifact} (hd : p.DefaultMinimalSource c b)
    (hout : Source.cost c b.rules (p'.base.outsideSources p.issue.zone) ≤
      Source.cost c b.rules (p.base.outsideSources p.issue.zone))
    (hcarry : ∃ x : Artifact, x.requirements = b.requirements ∧ x.behaviors = b.behaviors ∧ x.rules = b.rules ∧
      x.Correct ∧ x.Conforms ∧ Artifact.SameOutside p.issue.zone p'.base x ∧
      Source.cost c b.rules (x.zoneSources p.issue.zone) ≤ Source.cost c b.rules (b.zoneSources p.issue.zone)) :
    ∀ b', p'.DefaultMinimalSource c b' → NoWorse (Artifact.ruleSourceCost c) b' b := by
  intro b' hd'
  obtain ⟨x, hxq, hxv, hxu, hxc, hxf, hxo, hxz⟩ := hcarry
  have hk : r.result.requirements = r.base.requirements ∧ r.result.behaviors = r.base.behaviors ∧
      r.result.rules = r.base.rules := PullRequest.keeps_of_refactoring hr hres
  rw [hb, ha] at hk
  obtain ⟨hq, hv, hu, hm⟩ := hd
  obtain ⟨hq', hv', hu', hm'⟩ := hd'
  rw [hi, hk.1] at hq'
  rw [hi, hk.2.1] at hv'
  rw [hi, hk.2.2] at hu'
  have hbu : b'.rules = b.rules := hu'.trans hu.symm
  -- 載せ替えたものは、リファクタリングの後の既定路線と比べる相手の一つ
  have hle : Source.cost c b'.rules b'.sources ≤ Source.cost c x.rules x.sources :=
    hm'.2.2.2 x (hxq.trans (hq.trans hq'.symm)) (hxv.trans (hv.trans hv'.symm)) (hxu.trans hbu.symm) hxc hxf
      (by rw [hi]; exact hxo)
  -- 載せ替えたものの費用は、区域の中と外に分けて、`b` より大きくない
  have hx : Source.cost c x.rules x.sources ≤ Source.cost c b.rules b.sources := by
    rw [hxu, Artifact.sourceCost_split c b.rules x p.issue.zone, Artifact.sourceCost_split c b.rules b p.issue.zone,
      ← Artifact.SameOutside.outsideSources_eq hxo, ← Artifact.SameOutside.outsideSources_eq hm.2.2.1]
    exact Nat.add_le_add hxz hout
  show Rule.cost c b'.rules + Source.cost c b'.rules b'.sources ≤ Rule.cost c b.rules + Source.cost c b.rules b.sources
  rw [hbu] at hle ⊢
  exact Nat.add_le_add_left (Nat.le_trans hle (hxu ▸ hx)) _

end Knowledge.Development
