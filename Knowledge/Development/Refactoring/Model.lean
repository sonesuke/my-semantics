import Knowledge.Development.PullRequest.Model

/-! # リファクタリング

費用を下げる仕事は、二つに分かれる。変更の PR は、変更の周り（Issue の作業領域の中）を整える。リファクタリングは、変更と関係ない場所まで含めて、
作業領域のソースを組み替える。リファクタリングの Issue（`Task.Kind.refactoring`）は、なぜ（作業領域の読む費用が高いこと）と作業領域を持ち、
変更要件を持たない。

| | 縛り | 終わったか |
| --- | --- | --- |
| 段 | 条件（`Accepts`） | 程度（`NoWorse`） |
| 中身 | 仕様を変えない（`PullRequest.Keeps`） | 作業領域のソースの費用が、変更前より大きくない |

ルールの変更は、リファクタリングに含めない。ルールを変えると、覚える費用もソースを読む費用も変わり、ソースの組み替えとは別の判断になるため。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Accepts NoWorse)

open Knowledge.InformationArchitecture (Map)

/-- 作業領域の費用が大きくない（リファクタリングの終わったか）。変更後の成果物の作業領域のソースの費用が、作った時点の成果物より大きくない。
程度の段に置き、線を引かない。費用は開発者で決まるので、開発者 `c` を取る。 -/
def PullRequest.WorkAreaNoWorse (c : Developer) (p : PullRequest) : Prop :=
  NoWorse (Artifact.zoneSourceCost c p.issue.workArea) p.result p.base

/-- リファクタリングする。リファクタリングの Issue に応え、解決し（縛り：変えず、正しく、ルールに適合する）、作業領域の費用が大きくない。
解決（`PullRequest.Resolves`）は条件の段だけで決まり、リポジトリが Issue を解決済みとするのに使う。作業領域の費用は程度なので、
解決の判断には入れず、ここで添える。 -/
def PullRequest.Refactors (c : Developer) (p : PullRequest) : Prop :=
  p.issue.Refactoring ∧ p.Resolves ∧ p.WorkAreaNoWorse c

/-- リファクタリングする PR は、変えない（縛り）。 -/
theorem PullRequest.Refactors.keeps {c : Developer} {p : PullRequest} (h : p.Refactors c) : p.Keeps :=
  ((p.resolves_iff_of_refactoring h.1).mp h.2.1).1

/-- 縛りを破った PR は、リファクタリングの Issue を解決しない（条件の段：理由を書いても通らない）。 -/
theorem PullRequest.not_resolves_of_not_keeps {p : PullRequest} (h : p.issue.Refactoring) (hk : ¬p.Keeps) :
    ¬p.Resolves :=
  fun hr => hk ((p.resolves_iff_of_refactoring h).mp hr).1

/-! ## 土台

リファクタリングは、変更の PR をやりやすくする土台である。ソースの費用は作業領域の中と外の和に分かれ（`Artifact.sourceCost_split`）、
変更の PR の既定路線は作業領域の外を作った時点のままにする（`Change.outsideSources_eq_of_default`）ので、作業領域の外の費用を下げられるのは、リファクタリングだけである。

- リファクタリングの作業領域が変更の Issue の作業領域に含まれるなら、変更の PR の既定路線は変わらない（変更の PR でもできたことだから）。
- 土台になるのは、変更の Issue の作業領域の外の費用を下げた分である。 -/

/-- リファクタリングの PR が解決すれば、変更後の成果物の仕様は、作った時点の成果物と同じ。 -/
theorem PullRequest.keeps_of_refactoring {r : PullRequest} (hr : r.issue.Refactoring) (hres : r.Resolves) :
    r.Keeps :=
  ((r.resolves_iff_of_refactoring hr).mp hres).1

/-- 作業領域の外で一致し、仕様が同じ二つの断面から始めれば、同じ Issue の既定路線は同じである。 -/
theorem PullRequest.defaultMinimalSource_iff_of_sameOutside {c : Developer} {p p' : PullRequest}
    (hi : p'.issue = p.issue) (hs : p'.base.spec = p.base.spec)
    (ho : Artifact.SameOutside p.issue.workArea p.base p'.base) (b : Artifact) :
    p.DefaultMinimalSource c b ↔ p'.DefaultMinimalSource c b :=
  Change.defaultMinimalSource_iff_of_sameOutside (ch := p.change) (ch' := p'.change)
    (by simp [PullRequest.change, hi]) (by simp [PullRequest.change, hi]) hs ho b

/-- リファクタリングの作業領域が変更の Issue の作業領域に含まれ、リファクタリングの PR が自分の作業領域の外に触れずに解決すれば、
その上での変更の PR の既定路線は、リファクタリングがなかった場合と変わらない。リファクタリングが変えたのは、変更の Issue の作業領域の中だけで、
そこは変更の PR でも整えられたから。 -/
theorem PullRequest.defaultMinimalSource_iff_of_sub {c : Developer} {r p p' : PullRequest}
    (hr : r.issue.Refactoring) (hres : r.Resolves) (hz : ¬r.OutOfWorkArea) (hsub : r.issue.workArea.Sub p.issue.workArea)
    (hb : r.base = p.base) (ha : r.result = p'.base) (hi : p'.issue = p.issue) (b : Artifact) :
    p.DefaultMinimalSource c b ↔ p'.DefaultMinimalSource c b := by
  have hk : r.result.spec = r.base.spec := PullRequest.keeps_of_refactoring hr hres
  rw [hb, ha] at hk
  have ho : Artifact.SameOutside r.issue.workArea r.base r.result := Classical.not_not.mp hz
  rw [hb, ha] at ho
  exact PullRequest.defaultMinimalSource_iff_of_sameOutside hi hk (Map.Zone.SameOutside.mono hsub ho) b

/-- リファクタリングが土台になる。リファクタリングの PR が解決し、変更の Issue の作業領域の外のソースの費用を下げたとする（`hout`）。
変更の PR の、リファクタリングがなかった場合の既定路線 `b` の作業領域の中の組み替えが、リファクタリングの後の断面にも載せ替えられるなら
（`hcarry`：作業領域の外がリファクタリングの後のままで、仕様が `b` と同じで正しくルールに適合し、作業領域の中の費用が `b` より大きくないものがある）、
リファクタリングの後の既定路線の費用は、`b` より大きくならない（程度）。
載せ替えられることを仮定に置くのは、正しさが作業領域の中と外のコードの協調で決まり、作業領域の外を組み替えると、作業領域の中の組み替えがそのまま正しいとは限らないため。 -/
theorem PullRequest.default_cost_le_of_refactoring {c : Developer} {r p p' : PullRequest}
    (hr : r.issue.Refactoring) (hres : r.Resolves) (hb : r.base = p.base) (ha : r.result = p'.base)
    (hi : p'.issue = p.issue) {b : Artifact} (hd : p.DefaultMinimalSource c b)
    (hout : Source.cost c b.spec.rules (p'.base.outsideSources p.issue.workArea) ≤
      Source.cost c b.spec.rules (p.base.outsideSources p.issue.workArea))
    (hcarry : ∃ x : Artifact, x.spec = b.spec ∧
      x.Correct ∧ x.Conforms ∧ Artifact.SameOutside p.issue.workArea p'.base x ∧
      Source.cost c b.spec.rules (x.zoneSources p.issue.workArea) ≤ Source.cost c b.spec.rules (b.zoneSources p.issue.workArea)) :
    ∀ b', p'.DefaultMinimalSource c b' → NoWorse (Artifact.ruleSourceCost c) b' b := by
  intro b' hd'
  simp only [PullRequest.DefaultMinimalSource, Change.DefaultMinimalSource, PullRequest.change] at hd hd'
  obtain ⟨x, hxs, hxc, hxf, hxo, hxz⟩ := hcarry
  have hxu : x.spec.rules = b.spec.rules := congrArg Artifact.Spec.rules hxs
  have hk : r.result.spec = r.base.spec := PullRequest.keeps_of_refactoring hr hres
  rw [hb, ha] at hk
  obtain ⟨hs, hm⟩ := hd
  obtain ⟨hs', hm'⟩ := hd'
  rw [hi, hk] at hs'
  have hbs : b'.spec = b.spec := hs'.trans hs.symm
  have hbu : b'.spec.rules = b.spec.rules := congrArg Artifact.Spec.rules hbs
  -- 載せ替えたものは、リファクタリングの後の既定路線と比べる相手の一つ
  have hle : Source.cost c b'.spec.rules b'.sources ≤ Source.cost c x.spec.rules x.sources :=
    hm'.2.2.2 x (hxs.trans hbs.symm) hxc hxf (by rw [hi]; exact hxo)
  -- 載せ替えたものの費用は、作業領域の中と外に分けて、`b` より大きくない
  have hx : Source.cost c x.spec.rules x.sources ≤ Source.cost c b.spec.rules b.sources := by
    rw [hxu, Artifact.sourceCost_split c b.spec.rules x p.issue.workArea, Artifact.sourceCost_split c b.spec.rules b p.issue.workArea,
      ← Artifact.SameOutside.outsideSources_eq hxo, ← Artifact.SameOutside.outsideSources_eq hm.2.2.1]
    exact Nat.add_le_add hxz hout
  show Rule.cost c b'.spec.rules + Source.cost c b'.spec.rules b'.sources ≤ Rule.cost c b.spec.rules + Source.cost c b.spec.rules b.sources
  rw [hbu] at hle ⊢
  exact Nat.add_le_add_left (Nat.le_trans hle (hxu ▸ hx)) _

/-! ## エントロピー -/

/-- 作業領域の外で一致する二つの成果物は、比べる相手が同じ。仕様が同じなら、なお同じ。 -/
theorem Artifact.rival_iff_of_sameOutside {z : Map.Zone} {a a' b : Artifact} (hs : a'.spec = a.spec)
    (ho : Artifact.SameOutside z a a') : Artifact.Rival z a' b ↔ Artifact.Rival z a b := by
  unfold Artifact.Rival Artifact.SameOutside
  rw [hs]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, Map.Zone.SameOutside.trans ho h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, Map.Zone.SameOutside.trans (Map.Zone.SameOutside.symm ho) h4⟩

/-- 比べる相手が同じ二つの成果物は、最小の費用も同じ。 -/
theorem Artifact.leastSourceCost_eq_of_rival_iff (c : Developer) {z : Map.Zone} {a a' : Artifact}
    (hr : ∀ b, Artifact.Rival z a' b ↔ Artifact.Rival z a b) (hn : ¬∃ b, Artifact.Rival z a b) :
    a'.leastSourceCost c z = Source.cost c a'.spec.rules a'.sources ∧ a.leastSourceCost c z = Source.cost c a.spec.rules a.sources := by
  have hn' : ¬∃ b, Artifact.Rival z a' b := fun ⟨b, hb⟩ => hn ⟨b, (hr b).mp hb⟩
  constructor
  · simp only [Artifact.leastSourceCost]
    rw [dif_neg (fun ⟨_, b, hb, _⟩ => hn' ⟨b, hb⟩)]
  · simp only [Artifact.leastSourceCost]
    rw [dif_neg (fun ⟨_, b, hb, _⟩ => hn ⟨b, hb⟩)]

/-- リファクタリングは、作業領域のエントロピーを増やさない。仕様を変えず、作業領域の外に触れなければ、比べる相手も最小の費用も変わらず、
作業領域のソースの費用だけが大きくならないため。 -/
theorem PullRequest.Refactors.entropy_le {c : Developer} {p : PullRequest} (h : p.Refactors c) (hz : ¬p.OutOfWorkArea) :
    p.result.entropy c p.issue.workArea ≤ p.base.entropy c p.issue.workArea := by
  have hk : p.result.spec = p.base.spec := h.keeps
  have hso : Artifact.SameOutside p.issue.workArea p.base p.result := Classical.not_not.mp hz
  have hrules : p.result.spec.rules = p.base.spec.rules := congrArg Artifact.Spec.rules hk
  have hriv := fun b => Artifact.rival_iff_of_sameOutside (b := b) hk hso
  -- 今の費用は大きくならない
  have hcost : Source.cost c p.result.spec.rules p.result.sources ≤ Source.cost c p.base.spec.rules p.base.sources := by
    rw [Artifact.sourceCost_split c _ p.result p.issue.workArea, Artifact.sourceCost_split c _ p.base p.issue.workArea,
      hso.outsideSources_eq, hrules]
    have := h.2.2
    simp only [PullRequest.WorkAreaNoWorse, NoWorse, Artifact.zoneSourceCost, hrules] at this
    omega
  by_cases he : ∃ b, Artifact.Rival p.issue.workArea p.base b
  · -- 最小の費用は同じ
    have hle1 : p.result.leastSourceCost c p.issue.workArea ≤ p.base.leastSourceCost c p.issue.workArea := by
      obtain ⟨b, hb, hbe⟩ := Artifact.leastSourceCost_attained c he
      rw [← hbe]; exact Artifact.leastSourceCost_le c ((hriv b).mpr hb)
    have hle2 : p.base.leastSourceCost c p.issue.workArea ≤ p.result.leastSourceCost c p.issue.workArea := by
      obtain ⟨b0, hb0⟩ := he
      obtain ⟨b, hb, hbe⟩ := Artifact.leastSourceCost_attained c (a := p.result) ⟨b0, (hriv b0).mpr hb0⟩
      rw [← hbe]; exact Artifact.leastSourceCost_le c ((hriv b).mp hb)
    unfold Artifact.entropy
    omega
  · obtain ⟨h1, h2⟩ := Artifact.leastSourceCost_eq_of_rival_iff c hriv he
    unfold Artifact.entropy
    omega

end Knowledge.Development
