import Knowledge.Development.Artifact.Model

/-! # SSoT のモデル

同じ事実を、ずれ得る二か所に置かないこと。成果物の性質として問う。 -/

namespace Knowledge.Development

open Knowledge.Discipline (Justification Admits)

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
