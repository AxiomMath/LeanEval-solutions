module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.CharacterKummerData
public import LeanEval.Chowla.ChowlaDraft.SquarefreeNormCharacterRealization

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Kummer covers from squarefree norm characters

A squarefree norm character yields an actual irreducible tame Kummer cover, retaining the root-exclusion indicator even at inactive factors.
-/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section

/-- A divisor of the multiplicative-group order is nonzero in the finite field. -/
theorem finiteField_natCast_ne_zero_of_dvd_card_sub_one (E : Type*) [Field E] [Fintype E]
    {m : ℕ} (hm : m ∣ Fintype.card E - 1) : (m : E) ≠ 0 := by
  have hcard : ((Fintype.card E - 1 : ℕ) : E) ≠ 0 := by
    rw [Nat.cast_sub (Nat.le_of_lt (Fintype.one_lt_card (α := E))),
      FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  intro h
  obtain ⟨d, hd⟩ := hm
  apply hcard
  rw [hd, Nat.cast_mul, h, zero_mul]

/-- A squarefree norm character gives an actual irreducible tame Kummer cover. The separate
root-exclusion indicator is retained even at factors with exponent zero. -/
theorem exists_squarefree_norm_KummerCover (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite F] [Finite E]
    (P : F[X]) (hP : P.Monic) (hsq : Squarefree P)
    (hsplit : (P.map (algebraMap F E)).Splits)
    (χ : MulChar (AdjoinRoot P) ℂ) (hχ : χ ≠ 1)
    (hcard : orderOf χ ∣ Nat.card E - 1) :
    ∃ D : KummerCoverData E (Fin P.natDegree), ∃ θ : MulChar E ℂ,
      D.m = orderOf χ ∧ 1 < D.m ∧
      P.map (algebraMap F E) = ∏ i, (X - C (D.point i)) ∧
      orderOf θ = D.m ∧ (∀ i, D.exponent i < D.m) ∧
      (∑ i, D.exponent i) ≤ D.m * P.natDegree ∧
      (∀ x : E, χ (AdjoinRoot.mk P (normLinearPolynomial F E x)) =
        if ∀ i, x ≠ D.point i then θ (D.rhsPolynomial.eval x) else 0) ∧
      Irreducible D.polynomial := by
  classical
  let := Fintype.ofFinite E
  have hm := polynomial_mulChar_orderOf_pos hP χ
  have hm1 : 1 < orderOf χ := by
    have hn : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ
    omega
  have hcard' : orderOf χ ∣ Fintype.card E - 1 := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨α, hα, hfact, η, hηorder, hrep, hsupport⟩ :=
    exists_squarefree_norm_product_character_order F E P hP hsq hsplit χ
  obtain ⟨D, θ, hDm, hDpoint, hθ, he, hsum, hDrep, hirr⟩ :=
    exists_characterKummerData E (Fin P.natDegree) η hm hηorder hcard'
      (finiteField_natCast_ne_zero_of_dvd_card_sub_one E hcard') α hα
  refine ⟨D, θ, hDm, hDm.symm ▸ hm1, ?_, hDm.symm ▸ hθ, hDm.symm ▸ he, ?_, ?_, hirr⟩
  · simpa only [hDpoint] using hfact
  · simpa only [hDm, Fintype.card_fin] using hsum
  · intro x
    by_cases hx : ∀ i, x ≠ D.point i
    · rw [ite_eq_left hx, hrep]
      exact hDrep x (by simpa only [hDpoint] using hx)
    · rw [ite_eq_right hx]
      apply not_ne_iff.mp
      rw [hsupport]
      simpa only [hDpoint] using hx

end
end ChowlaAndTwinPrimeOverFqT
