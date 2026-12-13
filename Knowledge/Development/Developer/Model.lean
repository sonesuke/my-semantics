import Knowledge.Development.Artifact.Correctness
import Knowledge.Development.Task.WorkArea
import Knowledge.Development.Rule.Model
import Knowledge.Development.Source.Model
import Knowledge.Documentation.Model

/-! # 開発者のモデル

開発者は、これからソースを読む人。ルールとソースを読む費用は、読まれるたびにかかる。
承認者は、開発者たちに代わって、この費用が不当に増えないかを判断するゲートキーパーである（`PullRequest.approver`）。 -/

namespace Knowledge.Development

open Knowledge.Discipline (NoWorse)

open Knowledge.Documentation
open Knowledge.InformationArchitecture (Block Map)

/-- 開発者。これからソースを読む人。読む前の頭の中のモデル（どのルールを知っているか）によって、ソースの読みやすさが変わる。
読むのはコードとコメントの両方なので、読む費用はソースにかかる。費用の単位は何でもよいが、同じ基準で測る。
ソースはブロックの木なので、見出しと中身を読む費用を持ち、ソースを読む費用はブロックの木を読む費用とする。
ルールを覚えると、ソースが読みやすくなることを前提とする（`learned_helps`）。ルールは、ソースを読む費用を下げるために置くからである。
開発者は、ソースを読むほかに、自動の証拠で確かめられない振る舞いと、加えた外から見える振る舞い（自動の証拠が含んでいても、`Verification.trusted`）を
人として確かめ、逸脱の理由を書いて読む。この二つも人の認知負荷で、
Issue の割り方の費用（`Task.Plan.splitCost`）を測るのに使う。 -/
structure Developer where
  rule : Rule → Nat                              -- ルールを覚える費用
  learned : List Rule → MentalModel              -- それらのルールを覚えた後の頭の中のモデル
  heading : MentalModel → Source.Heading → Nat   -- その頭の中のモデルで、見出し（名前と型と docstring）を読む費用
  body : MentalModel → Source.Body → Nat         -- その頭の中のモデルで、中身（本文のコードとコメント）を読む費用
  learned_helps : ∀ rs rs' : List Rule, rs ⊆ rs' →
    (∀ h, heading (learned rs') h ≤ heading (learned rs) h) ∧ (∀ b, body (learned rs') b ≤ body (learned rs) b)
    -- 前提：覚えたルールが増えれば、見出しと中身を読む費用は大きくならない
  check : (b : Behavior) → b.guard.Case → Nat         -- 振る舞い `b` の組み合わせ（状態と引数の組）一つを、人が認知・操作して確かめる費用
  justify : Nat                                  -- 逸脱一つの理由を書いて読む費用（割る時点の見込み）

/-- 宣言のブロックを読む費用。頭の中のモデル `K` で、見出しは必ず読み、見出しで止まれないときだけ中身と下のブロックも読む（`Block.cost`）。 -/
noncomputable def Developer.blockCost (c : Developer) (K : MentalModel) (b : Source.Block) : Nat :=
  Block.cost (c.heading K) (c.body K) b

/-- ソースを読む費用。頭の中のモデル `K` で、ソースのブロックの木を読む費用の和。 -/
noncomputable def Developer.source (c : Developer) (K : MentalModel) (s : Source) : Nat :=
  (s.blocks.map (c.blockCost K)).sum

/-- よく構造化された、読ませない宣言のブロックは、同じ見出し（名前と型と docstring）のどのブロックより、読む費用が大きくない（程度）。
読む費用が見出しを読む費用に等しく（`Block.cost_of_wellStructured`）、見出しはどのブロックでも必ず読むため。 -/
theorem Developer.blockCost_of_wellStructured (c : Developer) (K : MentalModel) {b b' : Source.Block}
    (hw : b.WellStructured) (hs : b.intent = some .skip) (hh : b'.heading = b.heading) :
    NoWorse (c.blockCost K) b b' := by
  show c.blockCost K b ≤ c.blockCost K b'
  rw [Developer.blockCost, Block.cost_of_wellStructured _ _ hw hs, ← hh]
  exact Block.heading_le_cost _ _ b'

/-- ルールを覚える費用の合計。数で測らないのは、一つのルールにすべてを詰め込めるため。 -/
def Rule.cost (c : Developer) (rules : List Rule) : Nat :=
  (rules.map c.rule).sum

/-- ソースを読む費用の合計。それらのルールを覚えた開発者の頭の中のモデルで読む。 -/
noncomputable def Source.cost (c : Developer) (rules : List Rule) (ss : List Source) : Nat :=
  (ss.map (c.source (c.learned rules))).sum

/-- 区域のソースの費用。区域 `z` のソースを、成果物のルールを覚えた開発者の頭の中のモデルで読む費用の合計。 -/
noncomputable def Artifact.zoneSourceCost (c : Developer) (z : Map.Zone) (a : Artifact) : Nat :=
  Source.cost c a.spec.rules (a.zoneSources z)

private theorem sum_map_filter_add {β : Type} (l : List β) (P : β → Prop) [DecidablePred P] (h : β → Nat) :
    (l.map h).sum = ((l.filter fun x => decide (P x)).map h).sum + ((l.filter fun x => decide (¬P x)).map h).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : P x <;> simp [hx, ih] <;> omega

/-- 置き場所を、ソースなら読む費用で、そうでなければ 0 で数える。 -/
private noncomputable def placeCost (c : Developer) (rs : List Rule) : Place → Nat
  | .source s => c.source (c.learned rs) s
  | _ => 0

private theorem cost_filterMap (c : Developer) (rs : List Rule) (l : List Place) :
    Source.cost c rs (l.filterMap Place.source?) = (l.map (placeCost c rs)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;> simp_all [Source.cost, placeCost, Place.source?, List.filterMap_cons]

open Classical in
/-- ソースの費用は、区域の中と外の和に分かれる。ソースを読む費用はソース一つずつの和で、区域の中と外は断面のファイルを分けるため。 -/
theorem Artifact.sourceCost_split (c : Developer) (rs : List Rule) (a : Artifact) (z : Map.Zone) :
    Source.cost c rs a.sources = Source.cost c rs (a.zoneSources z) + Source.cost c rs (a.outsideSources z) := by
  simp only [Artifact.sources, Artifact.zoneSources, Artifact.outsideSources, Artifact.zonePlaces, Artifact.places,
    Map.Zone.files, Map.Zone.outsideFiles, Map.Zone.inside, Map.Zone.outside, cost_filterMap, List.map_map]
  rw [← Map.leaves_map_snd, List.map_map]
  exact sum_map_filter_add _ (fun x : List String × Place => z.Contains x.1) _

/-- ルールが増えれば、ルールを覚える費用は小さくならない。 -/
theorem Rule.cost_le_of_sublist (c : Developer) {rs rs' : List Rule} (h : rs.Sublist rs') :
    Rule.cost c rs ≤ Rule.cost c rs' := by
  unfold Rule.cost
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- 覚えたルールが増えれば、ソースを読む費用は大きくならない（前提 `Developer.learned_helps` から）。 -/
theorem Source.cost_le_of_subset (c : Developer) {rs rs' : List Rule} (h : rs ⊆ rs') (ss : List Source) :
    Source.cost c rs' ss ≤ Source.cost c rs ss := by
  obtain ⟨hh, hb⟩ := c.learned_helps rs rs' h
  unfold Source.cost
  induction ss with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    unfold Developer.source
    induction s.blocks with
    | nil => exact Nat.le_refl _
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (Block.cost_mono hh hb b) ihb

/-- ルールとソースの費用。ルールを増やすと、覚える費用は増え（`Rule.cost_le_of_sublist`）、ソースを読む費用は減る
（`Source.cost_le_of_subset`）ので、和で釣り合いを測る。 -/
noncomputable def Artifact.ruleSourceCost (c : Developer) (a : Artifact) : Nat :=
  Rule.cost c a.spec.rules + Source.cost c a.spec.rules a.sources

/-- 区域の中でソースが最小。区域 `z` の外が断面 `o` のままで、仕様（`Artifact.Spec`）が同じものの中で、
ソースの費用がどれより大きくない（程度）。区域の外は `o` のまま比べるので、区域の外の汚れは、最小かどうかに関わらない。 -/
def Artifact.MinimalSource (c : Developer) (a : Artifact) (z : Map.Zone) (o : Artifact) : Prop :=
  a.Correct ∧ a.Conforms ∧ Artifact.SameOutside z o a ∧
    ∀ b : Artifact, b.spec = a.spec → b.Correct → b.Conforms → Artifact.SameOutside z o b →
      NoWorse (fun x : Artifact => Source.cost c x.spec.rules x.sources) a b

/-- 断面全体を区域にすれば、区域の中でソースが最小であることは、成果物全体でソースが最小であること
（仕様が同じどの成果物より、ソースの費用が大きくない）になる。 -/
theorem Artifact.minimalSource_whole_iff (c : Developer) (o a : Artifact) :
    a.MinimalSource c Map.Zone.whole o ↔
      a.Correct ∧ a.Conforms ∧
        ∀ b : Artifact, b.spec = a.spec → b.Correct → b.Conforms →
          NoWorse (fun x : Artifact => Source.cost c x.spec.rules x.sources) a b := by
  constructor
  · rintro ⟨hc, hf, _, hm⟩
    exact ⟨hc, hf, fun b h1 h2 h3 => hm b h1 h2 h3 (Artifact.sameOutside_whole o b)⟩
  · rintro ⟨hc, hf, hm⟩
    exact ⟨hc, hf, Artifact.sameOutside_whole o a, fun b h1 h2 h3 _ => hm b h1 h2 h3⟩

/-! ## エントロピー

区域の中でソースが最小か（`Artifact.MinimalSource`）は二択でしか言えない。リポジトリがどれだけ乱れているかを程度として測るため、
今のソースの費用と、同じ仕様で達成できる最小の費用との差を、エントロピーと呼ぶ。仕様が同じなら設計ルールも同じで、
ルールを覚える費用は変わらないので、差はソースを読む費用の差になる。 -/

/-- 自然数の性質を満たすものがあれば、その中に最小のものがある。 -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hm : ∀ k, P k → n ≤ k
    · exact ⟨n, hn, hm⟩
    · simp only [Classical.not_forall, Classical.not_imp] at hm
      obtain ⟨k, hk, hlt⟩ := hm
      exact ih k (by omega) hk

/-- 比べる相手。区域 `z` の外が `a` のままで、仕様が同じで、正しく、ルールに適合する成果物。 -/
def Artifact.Rival (z : Map.Zone) (a b : Artifact) : Prop :=
  b.spec = a.spec ∧ b.Correct ∧ b.Conforms ∧ Artifact.SameOutside z a b

/-- 最小の費用。比べる相手のソースの費用のうち、最小のもの。相手がなければ、今の費用とする。 -/
noncomputable def Artifact.leastSourceCost (c : Developer) (a : Artifact) (z : Map.Zone) : Nat :=
  open Classical in
  if h : ∃ n, ∃ b, Artifact.Rival z a b ∧ Source.cost c b.spec.rules b.sources = n then
    Classical.choose (exists_least h)
  else Source.cost c a.spec.rules a.sources

/-- エントロピー。区域 `z` で、今のソースの費用が、同じ仕様で達成できる最小の費用を超える分。 -/
noncomputable def Artifact.entropy (c : Developer) (a : Artifact) (z : Map.Zone) : Nat :=
  Source.cost c a.spec.rules a.sources - a.leastSourceCost c z

/-- 最小の費用は、比べる相手のどれの費用より大きくない。 -/
theorem Artifact.leastSourceCost_le (c : Developer) {a b : Artifact} {z : Map.Zone} (hb : Artifact.Rival z a b) :
    a.leastSourceCost c z ≤ Source.cost c b.spec.rules b.sources := by
  have h : ∃ n, ∃ b, Artifact.Rival z a b ∧ Source.cost c b.spec.rules b.sources = n := ⟨_, b, hb, rfl⟩
  simp only [Artifact.leastSourceCost, h, dite_true]
  exact (Classical.choose_spec (exists_least h)).2 _ ⟨b, hb, rfl⟩

/-- 最小の費用は、比べる相手のどれかの費用である。 -/
theorem Artifact.leastSourceCost_attained (c : Developer) {a : Artifact} {z : Map.Zone}
    (h : ∃ b, Artifact.Rival z a b) : ∃ b, Artifact.Rival z a b ∧ Source.cost c b.spec.rules b.sources = a.leastSourceCost c z := by
  obtain ⟨b, hb⟩ := h
  have h' : ∃ n, ∃ b, Artifact.Rival z a b ∧ Source.cost c b.spec.rules b.sources = n := ⟨_, b, hb, rfl⟩
  simp only [Artifact.leastSourceCost, h', dite_true]
  exact (Classical.choose_spec (exists_least h')).1

/-- 正しく、ルールに適合する成果物は、自分自身と比べられる。 -/
theorem Artifact.rival_self {a : Artifact} (z : Map.Zone) (hc : a.Correct) (hf : a.Conforms) : Artifact.Rival z a a :=
  ⟨rfl, hc, hf, Map.Zone.SameOutside.refl z a.map⟩

/-- 正しく、ルールに適合する成果物では、エントロピーが 0 であることと、区域の中でソースが最小であることは一致する。 -/
theorem Artifact.entropy_eq_zero_iff (c : Developer) {a : Artifact} {z : Map.Zone} (hc : a.Correct) (hf : a.Conforms) :
    a.entropy c z = 0 ↔ a.MinimalSource c z a := by
  constructor
  · intro h
    refine ⟨hc, hf, Map.Zone.SameOutside.refl z a.map, fun b hs hbc hbf hso => ?_⟩
    have hle := Artifact.leastSourceCost_le c (a := a) ⟨hs, hbc, hbf, hso⟩
    have : Source.cost c a.spec.rules a.sources ≤ a.leastSourceCost c z := by
      unfold Artifact.entropy at h; omega
    have hr : b.spec.rules = a.spec.rules := congrArg Artifact.Spec.rules hs
    show Source.cost c a.spec.rules a.sources ≤ Source.cost c b.spec.rules b.sources
    omega
  · rintro ⟨_, _, _, hm⟩
    obtain ⟨b, ⟨hs, hbc, hbf, hso⟩, he⟩ := Artifact.leastSourceCost_attained c ⟨a, Artifact.rival_self z hc hf⟩
    have := hm b hs hbc hbf hso
    unfold Artifact.entropy
    simp only [NoWorse] at this
    omega

end Knowledge.Development
