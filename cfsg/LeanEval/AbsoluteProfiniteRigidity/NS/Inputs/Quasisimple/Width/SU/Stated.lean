module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Transport
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Generic
public import CFSG.ClassicalGroups.Unitary.Finite

/-!
# Width of the corpus models `StatedSU` and `StatedProj (StatedSU …)` (node `wSU-stated`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open CFSG.Open CFSG.LieType.Universal.Unitary

/-- Images under a surjective homomorphism preserve commutator width. -/
theorem commWidthLE_of_surjective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) {δ : ℕ} (h : CommWidthLE G δ) : CommWidthLE H δ := by
  intro y
  obtain ⟨g, rfl⟩ := hf y
  exact Width.IsCommProd.map f (h g)

/-- (`wSU-stated-even`) -/
theorem statedSU_even_isCommProd {K : Type} [Field K] [Finite K] {p f m : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hm : 3 ≤ m) (g : StatedSU (m + m) (p ^ f) K) :
    Width.IsCommProd 32 g := by
  have hσ := CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution (p := p) (f := f) hK
  let e := equivStatedSU hK (m + m)
  have h := su_even_isCommProd hσ hm (e.symm g)
  have := h.map e.toMonoidHom
  simpa using this

/-- (`wSU-stated-even-proj`) `PSU_{2m}`: width `≤ 32`. -/
theorem commWidthLE_statedProj_even {K : Type} [Field K] [Finite K] {p f m : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hm : 3 ≤ m) :
    CommWidthLE (StatedProj (StatedSU (m + m) (p ^ f) K)) 32 := by
  refine commWidthLE_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) ?_
  intro g
  exact statedSU_even_isCommProd hK hm g

/-- (`wSU-stated-odd`) -/
theorem statedSU_odd_isCommProd {K : Type} [Field K] [Finite K] {p f m : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hm : 3 ≤ m) (g : StatedSU (m + 1 + m) (p ^ f) K) :
    Width.IsCommProd 43 g := by
  have hσ := CFSG.ClassicalGroups.Unitary.isUnitaryInvolution_unitaryInvolution (p := p) (f := f) hK
  let e := equivStatedSU hK (m + 1 + m)
  have h := su_odd_isCommProd hσ hm (e.symm g)
  have := h.map e.toMonoidHom
  simpa using this

/-- (`wSU-stated-all`) Every `StatedSU n q K` with `n ≥ 6` has commutator width `≤ 43`. -/
theorem statedSU_isCommProd {K : Type} [Field K] [Finite K] {p f n : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hn : 6 ≤ n) (g : StatedSU n (p ^ f) K) :
    Width.IsCommProd 43 g := by
  obtain ⟨m, hm | hm⟩ : ∃ m, n = m + m ∨ n = m + 1 + m := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inl (by ring)⟩
    · exact ⟨k, Or.inr (by ring)⟩
  · subst hm
    exact (statedSU_even_isCommProd hK (by omega) g).mono (by norm_num)
  · subst hm
    exact statedSU_odd_isCommProd hK (by omega) g

/-- `PSU_n(q)`, `n ≥ 6`: width `≤ 43`, uniformly in the field. -/
theorem commWidthLE_statedProj {K : Type} [Field K] [Finite K] {p f n : ℕ} [Fact p.Prime]
    [CharP K p] (hK : Nat.card K = (p ^ f) ^ 2) (hn : 6 ≤ n) :
    CommWidthLE (StatedProj (StatedSU n (p ^ f) K)) 43 := by
  refine commWidthLE_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) ?_
  intro g
  exact statedSU_isCommProd hK hn g

end NikolovSegal.Quasisimple.Width.SU
