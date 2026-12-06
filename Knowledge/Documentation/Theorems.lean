import Knowledge.Documentation.Model

/-! # 読む費用についての定理

文書を書き換えたとき、読者にとっての読む費用がどう変わるか。
仮定からの帰結であり、具体的な文書が仮定を満たすかは別に確かめる。 -/

namespace Knowledge.Documentation

open Knowledge.Discipline (NoWorse)

namespace Reader

variable (R : Reader)

/-! ## 読む費用 -/

/-- 節一つを読む費用は、読む費用を超えない。 -/
theorem blockCost_le_totalCost {d : Document} {s : Section} (hs : s ∈ d.sections) :
    R.blockCost s ≤ R.totalCost d := by
  have := R.blockCost_le_treeCost hs
  simp only [Reader.totalCost]
  omega

/-- 節が一つでもある文書は、読む費用が正である。 -/
theorem totalCost_pos {d : Document} (h : d.sections ≠ []) : 0 < R.totalCost d := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ h
  exact Nat.lt_of_lt_of_le (R.blockCost_pos s) (R.blockCost_le_totalCost hs)

/-! ## 種類 -/

/-- 種類に従う文書は、種類の費用がかからない。 -/
theorem genreCost_eq_zero_of_conforms (d : Document) (h : d.Conforms) : R.genreCost d = 0 := by
  simp [Reader.genreCost, h]

/-- 種類を期待する読者にとって、ブロックの木の費用と語彙の費用が同じで種類に従わない文書は、種類に従う文書より、
読む費用が大きい（程度）。種類に従わないときの費用が正で、その分だけ高くなる。 -/
theorem totalCost_lt_of_conforms (d d' : Document) (h : d.Conforms) (hdev : ¬d'.Conforms)
    (hexp : R.expects d'.genre) (hsur : 0 < R.surprise)
    (hb : R.treeCost d = R.treeCost d') (hv : R.vocabularyCost d = R.vocabularyCost d') :
    ¬NoWorse R.totalCost d' d := by
  apply Nat.not_le.mpr
  have h0 := R.genreCost_eq_zero_of_conforms d h
  have h1 : R.genreCost d' = R.surprise := by simp [Reader.genreCost, hexp, hdev]
  simp only [Reader.totalCost, h0, h1, hb, hv]
  omega

/-! ## 語彙 -/

/-- 知らない語がない文書は、語彙の費用がかからない。 -/
theorem vocabularyCost_eq_zero (d : Document) (h : d.unfamiliar R.initial = []) : R.vocabularyCost d = 0 := by
  simp [Reader.vocabularyCost, h]

/-- 読者による優劣の逆転。専門用語で短く書いた文書 `eₛ` と、既知の言葉で長く書いた文書 `eₗ` について、
どちらも種類に従い、ブロックの木の費用は `rₛ < rₗ` とする。熟練者はどちらの語も知っており、
初心者は `eₛ` に知らない語が `k` 個あり、`eₗ` の語はどれも知っている。`rₗ < rₛ + 初心者の lookup × k` なら、
熟練者には `eₗ` が `eₛ` より、初心者には `eₛ` が `eₗ` より高い（程度）。文書の短さだけから、読者を問わない優劣は決まらない。 -/
theorem cost_reverses (expert novice : Reader) (eₛ eₗ : Document) (rₛ rₗ k : Nat)
    (hcs : eₛ.Conforms) (hcl : eₗ.Conforms)
    (hes : expert.treeCost eₛ = rₛ) (hel : expert.treeCost eₗ = rₗ)
    (hns : novice.treeCost eₛ = rₛ) (hnl : novice.treeCost eₗ = rₗ)
    (hus : eₛ.unfamiliar expert.initial = []) (hul : eₗ.unfamiliar expert.initial = [])
    (hks : (eₛ.unfamiliar novice.initial).length = k) (hkl : eₗ.unfamiliar novice.initial = [])
    (h₁ : rₛ < rₗ) (h₂ : rₗ < rₛ + novice.lookup * k) :
    ¬NoWorse expert.totalCost eₗ eₛ ∧ ¬NoWorse novice.totalCost eₛ eₗ := by
  rw [NoWorse, NoWorse, Nat.not_le, Nat.not_le]
  simp only [Reader.totalCost, genreCost_eq_zero_of_conforms _ _ hcs, genreCost_eq_zero_of_conforms _ _ hcl,
    Reader.vocabularyCost, hus, hul, hks, hkl, hes, hel, hns, hnl, List.length_nil, Nat.mul_zero]
  omega

end Reader

end Knowledge.Documentation
