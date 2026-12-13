import Knowledge.Development.Artifact.Model

/-! # SSoT のモデル

同じ事実を、ずれ得る二か所に置かないこと。成果物の性質として問う。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)
open Knowledge.Documentation (Document)

/-! ## 置き場所と事実 -/

opaque Fact.impl : NonemptyType

/-- 事実。断面のどこかに置かれる、一つの知識。 -/
abbrev Fact : Type := Fact.impl.type

instance : Nonempty Fact := Fact.impl.property

/-- `l.Has f` は「置き場所 `l` が、事実 `f` を持つ」。 -/
opaque Place.Has : Place → Fact → Prop

/-- 断面の置き場所は、成果物のドキュメント・ソース・それ以外のどれかである。 -/
theorem Artifact.mem_places (a : Artifact) (l : Place) :
    l ∈ a.places ↔
      (∃ d ∈ a.documents, l = .document d) ∨ (∃ s ∈ a.sources, l = .source s) ∨
        ∃ o ∈ a.others, l = .other o := by
  simp only [Artifact.documents, Artifact.sources, Artifact.others, List.mem_filterMap]
  constructor
  · intro h
    cases l with
    | document d => exact .inl ⟨d, ⟨_, h, rfl⟩, rfl⟩
    | source s => exact .inr (.inl ⟨s, ⟨_, h, rfl⟩, rfl⟩)
    | other o => exact .inr (.inr ⟨o, ⟨_, h, rfl⟩, rfl⟩)
  · rintro (⟨d, ⟨l', hl, he⟩, rfl⟩ | ⟨s, ⟨l', hl, he⟩, rfl⟩ | ⟨o, ⟨l', hl, he⟩, rfl⟩) <;>
      cases l' <;> simp_all [Place.source?]

/-! ## 抽象度

要件・ルールのようなどうあるべきかと、ソースのようなどう作ったかは、抽象度が違う。抽象度の高いものは、低いものをいくつも包み込む
（一つの要件を満たす実装は何通りもある）ので、抽象度の違うものが同じ事実になることはない。そこで、事実はどれか一つの抽象度に属するとし、
抽象度を事実の関数で持つ。 -/

/-- 事実の抽象度。大きいほど抽象的。 -/
opaque Fact.level : Fact → Nat

/-- 置き場所の抽象度。 -/
opaque Place.level : Place → Nat

/-- 抽象度が揃っている。断面のどの置き場所も、自分の抽象度の事実だけを持つ。
ドキュメントがソースを言い直すと、ドキュメントにソースの抽象度の事実が入り、揃わなくなる。 -/
def Artifact.Leveled (a : Artifact) : Prop :=
  ∀ l ∈ a.places, ∀ f, l.Has f → f.level = l.level

/-- 抽象度が揃った断面では、抽象度の違う二つの置き場所は、同じ事実を持たない。 -/
theorem Artifact.Leveled.not_has_of_level_ne {a : Artifact} (h : a.Leveled) {l m : Place}
    (hl : l ∈ a.places) (hm : m ∈ a.places) (hne : l.level ≠ m.level) (f : Fact) (hf : l.Has f) : ¬m.Has f :=
  fun hg => hne ((h l hl f hf).symm.trans (h m hm f hg))

/-- 抽象度が揃った断面で、ドキュメントの抽象度がソースより高ければ、二つは同じ事実を持たない。
ずれが起きても写しのずれではなく、正しさ（`Artifact.Correct`）や適合（`Artifact.Conforms`）の問題になる。 -/
theorem Artifact.Leveled.document_source {a : Artifact} (h : a.Leveled) {d : Document} {s : Source}
    (hd : d ∈ a.documents) (hs : s ∈ a.sources) (hlt : (Place.source s).level < (Place.document d).level)
    (f : Fact) (hf : (Place.document d).Has f) : ¬(Place.source s).Has f :=
  h.not_has_of_level_ne ((a.mem_places _).mpr (.inl ⟨d, hd, rfl⟩))
    ((a.mem_places _).mpr (.inr (.inl ⟨s, hs, rfl⟩))) (Nat.ne_of_gt hlt) f hf

/-! ## SSoT

同じ事実が、独立に書き換えられる二か所に置かれると、片方だけが直されてずれる。問題は二か所にあることではなく、ずれ得ることである。
ずれない写しは問題にならず、ずれ得る写しも理由があれば認める。SSoT は、誰が読むかによらず成果物を見れば決まるので、
開発者ではなく成果物の性質として、`Artifact.Correct`・`Artifact.Conforms` と並べて置く。 -/

/-- `c.DerivedFrom o` は「置き場所 `c` が、置き場所 `o` から機械的に求まる」。 -/
opaque Place.DerivedFrom : Place → Place → Prop

/-- `a.ChecksMatch o c` は「置き場所 `o` と `c` の一致が、断面 `a` の中で確かめられている」（一致を確かめる検査が断面にある）。 -/
opaque Artifact.ChecksMatch : Artifact → Place → Place → Prop

/-- `c.Cites o j` は「写し `c` が、正本 `o` と、そうあり続ける理由 `j` を、自分の中に持つ」。
この理由は写しのそばに置く事実で、写しを入れた PR に書く「その時点の理由」とは別の事実である。 -/
opaque Place.Cites : Place → Place → Justification → Prop

/-- ずれない写し。写し `c` が、正本 `o` から機械的に求まり、一致が断面の中で確かめられている。ずれないので、逸脱ではない。 -/
def Artifact.SyncedCopy (a : Artifact) (o c : Place) : Prop :=
  c.DerivedFrom o ∧ a.ChecksMatch o c

/-- 理由つきの写し。断面にある写し `c` が、断面にある正本 `o` と、そうあり続ける理由を、自分の中に持つ。ずれ得るので、逸脱である。 -/
def Artifact.JustifiedCopy (a : Artifact) (o c : Place) : Prop :=
  o ∈ a.places ∧ c ∈ a.places ∧ ∃ j, c.Cites o j

/-- SSoT に従う。同じ事実を持つ二つの置き場所が、同じものか、一方が他方のずれない写しであるか、
一方が他方の理由つきの写しとして、そうあり続ける理由を持つ（逸脱の段）。
同じ中身のファイルが二つあっても別の置き場所なので、置き場所は値ではなく、断面の中の位置で比べる。 -/
def Artifact.SingleSource (a : Artifact) : Prop :=
  ∀ (i j : Fin a.places.length) (f : Fact), a.places[i].Has f → a.places[j].Has f →
    Admits (i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i])
      fun r => a.places[j].Cites a.places[i] r ∨ a.places[i].Cites a.places[j] r

/-- 抽象度が揃った断面では、SSoT は同じ抽象度の置き場所どうしだけで問えばよい。抽象度の違う置き場所は、同じ事実を持たないため。 -/
theorem Artifact.singleSource_iff_of_leveled {a : Artifact} (h : a.Leveled) :
    a.SingleSource ↔ ∀ (i j : Fin a.places.length) (f : Fact), a.places[i].level = a.places[j].level →
      a.places[i].Has f → a.places[j].Has f →
      Admits (i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i])
        fun r => a.places[j].Cites a.places[i] r ∨ a.places[i].Cites a.places[j] r := by
  constructor
  · intro hs i j f _ hi hj
    exact hs i j f hi hj
  · intro hs i j f hi hj
    exact hs i j f ((h _ (List.getElem_mem _) f hi).symm.trans (h _ (List.getElem_mem _) f hj)) hi hj

/-- 逸脱がなければ（理由つきの写しがなければ）、SSoT に従う断面では、同じ事実を持つ二つの置き場所は、
同じものか、一方が他方のずれない写しである。 -/
theorem Artifact.SingleSource.synced_of_no_justified {a : Artifact} (h : a.SingleSource)
    (hn : ∀ o c, ¬a.JustifiedCopy o c) (i j : Fin a.places.length) (f : Fact)
    (hi : a.places[i].Has f) (hj : a.places[j].Has f) :
    i = j ∨ a.SyncedCopy a.places[i] a.places[j] ∨ a.SyncedCopy a.places[j] a.places[i] := by
  rcases h i j f hi hj with hp | ⟨r, hr | hr⟩
  · exact hp
  · exact absurd ⟨List.getElem_mem _, List.getElem_mem _, r, hr⟩ (hn _ _)
  · exact absurd ⟨List.getElem_mem _, List.getElem_mem _, r, hr⟩ (hn _ _)

end Knowledge.Development
