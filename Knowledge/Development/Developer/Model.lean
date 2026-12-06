import Knowledge.Development.Artifact.Model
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
ルールを覚えると、ソースが読みやすくなることを前提とする（`learned_helps`）。ルールは、ソースを読む費用を下げるために置くからである。 -/
structure Developer where
  rule : Rule → Nat                              -- ルールを覚える費用
  learned : List Rule → MentalModel              -- それらのルールを覚えた後の頭の中のモデル
  heading : MentalModel → Source.Heading → Nat   -- その頭の中のモデルで、見出し（名前と型と docstring）を読む費用
  body : MentalModel → Source.Body → Nat         -- その頭の中のモデルで、中身（本文のコードとコメント）を読む費用
  learned_helps : ∀ rs rs' : List Rule, rs ⊆ rs' →
    (∀ h, heading (learned rs') h ≤ heading (learned rs) h) ∧ (∀ b, body (learned rs') b ≤ body (learned rs) b)
    -- 前提：覚えたルールが増えれば、見出しと中身を読む費用は大きくならない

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
  Source.cost c a.rules (a.zoneSources z)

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
  Rule.cost c a.rules + Source.cost c a.rules a.sources

/-- 区域の中でソースが最小。区域 `z` の外が断面 `o` のままで、要求・振る舞い・ルールが同じものの中で、
ソースの費用がどれより大きくない（程度）。区域の外は `o` のまま比べるので、区域の外の汚れは、最小かどうかに関わらない。 -/
def Artifact.MinimalSource (c : Developer) (a : Artifact) (z : Map.Zone) (o : Artifact) : Prop :=
  a.Correct ∧ a.Conforms ∧ Artifact.SameOutside z o a ∧
    ∀ b : Artifact, b.requirements = a.requirements → b.behaviors = a.behaviors →
      b.rules = a.rules → b.Correct → b.Conforms → Artifact.SameOutside z o b →
      NoWorse (fun x : Artifact => Source.cost c x.rules x.sources) a b

/-- 断面全体を区域にすれば、区域の中でソースが最小であることは、成果物全体でソースが最小であること
（要求・振る舞い・ルールが同じどの成果物より、ソースの費用が大きくない）になる。 -/
theorem Artifact.minimalSource_whole_iff (c : Developer) (o a : Artifact) :
    a.MinimalSource c Map.Zone.whole o ↔
      a.Correct ∧ a.Conforms ∧
        ∀ b : Artifact, b.requirements = a.requirements → b.behaviors = a.behaviors →
          b.rules = a.rules → b.Correct → b.Conforms →
          NoWorse (fun x : Artifact => Source.cost c x.rules x.sources) a b := by
  constructor
  · rintro ⟨hc, hf, _, hm⟩
    exact ⟨hc, hf, fun b h1 h2 h3 h4 h5 => hm b h1 h2 h3 h4 h5 (Artifact.sameOutside_whole o b)⟩
  · rintro ⟨hc, hf, hm⟩
    exact ⟨hc, hf, Artifact.sameOutside_whole o a, fun b h1 h2 h3 h4 h5 _ => hm b h1 h2 h3 h4 h5⟩

end Knowledge.Development
