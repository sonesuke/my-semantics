import Knowledge.Development.Artifact.Model
import Knowledge.Development.Rule.Model

/-! # 変更要件のモデル

変更要件は、仕様をどう変えるか。Issue と PR の範囲が持つ。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification)

open Knowledge.InformationArchitecture (Map)

/-- ファイル。断面の地図。葉はドキュメント・ソース・それ以外のどれか。PR が変えるのは、断面のこの部分である。 -/
structure Artifact.Files where
  map : Map Place  -- 断面の地図
  refs : List String → List (List String)  -- 置き場所の参照（`Artifact.refs`）

/-- 差分。操作ではなく前後の組にするのは、どの成果物に対する差分かを自分で示すため。 -/
structure Artifact.Diff where
  before : Artifact  -- 変更前
  after : Artifact   -- 変更後

/-- 変更要件。仕様をどう変えるか。ファイル（ドキュメント・ソース・それ以外）の変更は持たない。
変更前の状態を持たず変え方として持つのは、どの時点の成果物にも当てられるようにするため。
理由は差の正当化ではなく、要求の価値を述べる。
提案する要件は、変え方とは別に要件として持つ。変え方は、どの時点の要件の並びに当てても、提案する要件を加える。 -/
structure Artifact.ChangeRequest where
  proposed : List Requirement                         -- 提案する要件
  requirements : List Requirement → List Requirement  -- 要件の変え方
  proposed_mem : ∀ rs, ∀ r ∈ proposed, r ∈ requirements rs  -- 変え方は、提案する要件を加える
  behaviors : List Behavior → List Behavior           -- 振る舞いの変え方
  rules : List Rule → List Rule                       -- 設計ルールの変え方
  useCases : List UseCase → List UseCase              -- ユースケースの変え方
  derivedFrom : (Requirement → List Requirement.Basis) → Requirement → List Requirement.Basis  -- 要件の出どころの変え方
  constraints : List Constraint → List Constraint     -- 制約の変え方
  ruleBasis : (Rule → List Requirement) → Rule → List Requirement  -- ルールの出どころの変え方
  ruleJudgment : (Rule → Option Justification) → Rule → Option Justification  -- ルールの判断の変え方
  justification : Justification                       -- なぜこの変更を求めるか

/-- 変更要件が提案する要件の葉。満たされたかは、葉の命題一つずつで判断できる。 -/
def Artifact.ChangeRequest.atoms (cr : Artifact.ChangeRequest) : List Proposition :=
  (cr.proposed.map Requirement.atoms).flatten

/-- 詰め終わった。提案する要件の葉がどれも形式的に検証できる。 -/
def Artifact.ChangeRequest.Refined (cr : Artifact.ChangeRequest) : Prop :=
  ∀ p ∈ cr.atoms, p.Formal

/-- 要件一つずつが、使う人から見た言葉（上のコンテキスト `upper`）で書かれている。
層で横に分けると内部の振る舞いの言葉になり、満たしても困りごとがどう解消するかが見えにくい。 -/
def Artifact.ChangeRequest.RequestWorded (cr : Artifact.ChangeRequest)
    (upper : Knowledge.DomainModeling.Context) : Prop :=
  ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ upper.words

/-- 上のコンテキストが断面のユースケースの語でできていれば、使う人から見た言葉で書かれているとは、要件の葉の語がどれもユースケースの語であること。 -/
theorem Artifact.ChangeRequest.requestWorded_iff_of_speaksUseCases {a : Artifact} {upper : DomainModeling.Context}
    (h : a.SpeaksUseCases upper) (cr : Artifact.ChangeRequest) :
    cr.RequestWorded upper ↔ ∀ p ∈ cr.atoms, ∀ w ∈ p.words, w ∈ a.useCaseWords := by
  unfold Artifact.ChangeRequest.RequestWorded
  exact forall₂_congr fun _ _ => forall₂_congr fun w _ => h w

/-- 変更要件を当てた成果物。適用先 `a` に変更要件 `cr` を当て、ファイルを `fs` にしたもの。 -/
def Artifact.ChangeRequest.apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) : Artifact :=
  { requirements := cr.requirements a.requirements
    behaviors := cr.behaviors a.behaviors
    map := fs.map
    refs := fs.refs
    rules := cr.rules a.rules
    useCases := cr.useCases a.useCases
    derivedFrom := cr.derivedFrom a.derivedFrom
    constraints := cr.constraints a.constraints
    ruleBasis := cr.ruleBasis a.ruleBasis
    ruleJudgment := cr.ruleJudgment a.ruleJudgment }

/-- 変更要件を、仕様に当てたもの。 -/
def Artifact.ChangeRequest.applySpec (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Artifact.Spec :=
  ⟨cr.requirements s.requirements, cr.behaviors s.behaviors, cr.rules s.rules, cr.useCases s.useCases,
    cr.derivedFrom s.derivedFrom, cr.constraints s.constraints, cr.ruleBasis s.ruleBasis,
    cr.ruleJudgment s.ruleJudgment⟩

/-- 変更要件を当てた成果物の仕様は、変更要件を仕様に当てたもの。 -/
theorem Artifact.ChangeRequest.spec_apply (cr : Artifact.ChangeRequest) (a : Artifact) (fs : Artifact.Files) :
    (cr.apply a fs).spec = cr.applySpec a.spec :=
  rfl

/-- ルールを変える。仕様 `s` に当てると、ルールか、その出どころか、判断が変わる。
設計ルールは、要件を実現するときの枠なので、変えるには、変更要件がそれを明示的に求めていなければならない（`PullRequest.RulesRequested`）。 -/
def Artifact.ChangeRequest.ChangesRules (cr : Artifact.ChangeRequest) (s : Artifact.Spec) : Prop :=
  cr.rules s.rules ≠ s.rules ∨ cr.ruleBasis s.ruleBasis ≠ s.ruleBasis ∨ cr.ruleJudgment s.ruleJudgment ≠ s.ruleJudgment

/-- 何も変えない変更要件。何も提案せず、仕様をそのままにする。理由 `j` だけを持つ。 -/
def Artifact.ChangeRequest.keep (j : Justification) : Artifact.ChangeRequest where
  proposed := []
  requirements := id
  proposed_mem := by simp
  behaviors := id
  rules := id
  useCases := id
  derivedFrom := id
  constraints := id
  ruleBasis := id
  ruleJudgment := id
  justification := j

/-- 何も変えない変更要件は、仕様をそのままにする。 -/
theorem Artifact.ChangeRequest.applySpec_keep (j : Justification) (s : Artifact.Spec) :
    (Artifact.ChangeRequest.keep j).applySpec s = s :=
  rfl

/-- 変更要件を当てた成果物は、提案した要件を、取り込まれた要件として持つ。 -/
theorem Artifact.ChangeRequest.proposed_mem_apply (cr : Artifact.ChangeRequest) (a : Artifact)
    (fs : Artifact.Files) {r : Requirement} (hr : r ∈ cr.proposed) :
    r ∈ (cr.apply a fs).requirements :=
  cr.proposed_mem a.requirements r hr

/-! ## 振る舞いの変化 -/

/-- 振る舞いの変化。操作の名前で前後を対応づけ、加える・除く・変えるに分ける。
ガードが変わるのも、振る舞いを変えること（`modify`）である（`Behavior.changes_replace`）。
外から見える振る舞いのガードを変えれば、外から見える変化として数えられる（`Behavior.changes_replace_exposed`）。 -/
inductive Behavior.Change where
  | add (b : Behavior)              -- 加える（前に同じ名前の振る舞いがない）
  | remove (b : Behavior)           -- 除く（後に同じ名前の振る舞いがない）
  | modify (old new : Behavior)     -- 変える（同じ名前の振る舞いのガードか期待値か因子か引数の因子が変わる）

/-- 変化の名前。変化した振る舞いの、操作の名前。変える（`modify`）では、後の振る舞いの名前で、前の振る舞いと同じ名前である。 -/
def Behavior.Change.name : Behavior.Change → String
  | .add b => b.name
  | .remove b => b.name
  | .modify _ new => new.name

/-- 外から見える変化。変化の前か後の振る舞いが、外から見える。 -/
def Behavior.Change.Exposed : Behavior.Change → Prop
  | .add b => b.Exposed
  | .remove b => b.Exposed
  | .modify old new => old.Exposed ∨ new.Exposed

open Classical in
/-- 振る舞いの並び `before` から `after` への変化。`after` にだけある振る舞いは、`before` にだけある同じ名前の振る舞いがあれば
それを変えたもの、なければ加えたもの。`before` にだけある振る舞いで、`after` にだけある同じ名前の振る舞いがないものは、除いたもの。 -/
noncomputable def Behavior.changes (before after : List Behavior) : List Behavior.Change :=
  let gone := before.filter fun b => decide (b ∉ after)
  let fresh := after.filter fun b => decide (b ∉ before)
  (fresh.map fun b => match gone.find? (fun o => decide (o.name = b.name)) with
    | some o => .modify o b
    | none => .add b) ++
  ((gone.filter fun o => decide ¬∃ b ∈ fresh, b.name = o.name).map .remove)

/-- 振る舞いの並びが変わらなければ、変化はない。 -/
theorem Behavior.changes_self (l : List Behavior) : Behavior.changes l l = [] := by
  simp [Behavior.changes]

/-- 名前が重ならない並びどうしでは、変化は、名前ごとに高々一つである。一つの操作が、加えて除かれたり、二通りに変わったりしない。 -/
theorem Behavior.changes_names_nodup {before after : List Behavior}
    (hb : (before.map (·.name)).Nodup) (ha : (after.map (·.name)).Nodup) :
    ((Behavior.changes before after).map Behavior.Change.name).Nodup := by
  unfold Behavior.changes
  simp only [List.map_append, List.map_map]
  rw [List.map_congr_left (g := Behavior.name) (fun b _ => by simp only [Function.comp]; split <;> rfl)]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact ha.sublist (List.filter_sublist.map _)
  · simp only [Function.comp_def, Behavior.Change.name]
    exact hb.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
  · intro x hx y hy hxy
    simp only [List.mem_map, List.mem_filter, Function.comp_def, Behavior.Change.name] at hx hy
    obtain ⟨b, ⟨hb, hbn⟩, rfl⟩ := hx
    obtain ⟨o, ⟨⟨_, _⟩, hno⟩, rfl⟩ := hy
    simp only [decide_eq_true_eq, not_exists, not_and] at hno hbn
    exact hno b (List.mem_filter.mpr ⟨hb, by simpa using hbn⟩) hxy

/-- 名前が重ならない並びで、振る舞い `b` を、同じ名前の別の振る舞い `b'` に替えると、変化は、`b` を `b'` に変える（`modify`）一つだけである。
ガードだけが違う振る舞いに替えても、変える（`modify`）に数えられる。 -/
theorem Behavior.changes_replace {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : ((l₁ ++ b :: l₂).map (·.name)).Nodup) (hn : b'.name = b.name) (hne : b' ≠ b) :
    Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂) = [.modify b b'] := by
  have hx : ∀ x ∈ l₁ ++ l₂, x.name ≠ b.name := by
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hd
    intro x hx he
    rcases List.mem_append.mp hx with h | h
    · exact hd.2.2 _ (List.mem_map.mpr ⟨x, h, rfl⟩) _ List.mem_cons_self he
    · exact hd.2.1.1 (List.mem_map.mpr ⟨x, h, he⟩)
  have hb : b ∉ l₁ ∧ b ∉ l₂ := by
    constructor <;> intro h <;> exact hx b (by simp [h]) rfl
  have hb' : b' ∉ l₁ ∧ b' ∉ l₂ := by
    constructor <;> intro h <;> exact hx b' (by simp [h]) hn
  open Classical in
  have hg : (l₁ ++ b :: l₂).filter (fun x => decide (x ∉ l₁ ++ b' :: l₂)) = [b] := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha]),
      List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha])]
    simp [hb.1, hb.2, hne.symm]
  open Classical in
  have hf : (l₁ ++ b' :: l₂).filter (fun x => decide (x ∉ l₁ ++ b :: l₂)) = [b'] := by
    rw [List.filter_append, List.filter_cons, List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha]),
      List.filter_eq_nil_iff.mpr (fun a ha => by simp [ha])]
    simp [hb'.1, hb'.2, hne]
  unfold Behavior.changes
  rw [hg, hf]
  simp [hn]

open Classical in
/-- 名前が重ならない並びで、外から見える振る舞いを同じ名前の別の振る舞いに替えると、その変化は外から見える。
ガードだけを変えても、外の巻き込みに数えられる。 -/
theorem Behavior.changes_replace_exposed {l₁ l₂ : List Behavior} {b b' : Behavior}
    (hd : ((l₁ ++ b :: l₂).map (·.name)).Nodup) (hn : b'.name = b.name) (hne : b' ≠ b) (he : b.Exposed) :
    (Behavior.changes (l₁ ++ b :: l₂) (l₁ ++ b' :: l₂)).filter (fun x => decide x.Exposed) = [.modify b b'] := by
  rw [Behavior.changes_replace hd hn hne]
  simp [Behavior.Change.Exposed, he]

end Knowledge.Development
