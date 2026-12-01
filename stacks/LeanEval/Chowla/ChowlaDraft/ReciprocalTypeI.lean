import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalCoprimeInclusion
import LeanEval.Chowla.ChowlaDraft.ReciprocalShellCompletion

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Type I reciprocal sums

Norm bounds for the Type I sums built from the reciprocal monic shell (`reciprocalMonicShell_norm_le`, `reciprocalMonicShellCoprime_norm_le`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]
local instance reciprocalTypeIPrimeFact {C : F[X]} (P : polynomialPrimeFactor C) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible C P⟩
local instance reciprocalTypeIPrimeFinite {C : F[X]} (P : polynomialPrimeFactor C) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible C P).ne_zero
local instance reciprocalTypeIPrimeFintype {C : F[X]} (P : polynomialPrimeFactor C) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

omit [Finite F] in
/-- The elementary unit bound for the complex-valued polynomial Möbius function. -/
theorem norm_complex_moebius_le_one (D : F[X]) : ‖(moebius D : ℂ)‖≤1 := by
  unfold moebius
  split_ifs <;> simp

/-- A single reciprocal shell has a long-range plus square-root bound.
The real exponent preserves the saving when the degree is below the conductor. -/
theorem reciprocalMonicShell_norm_le {C : F[X]} [Fintype (AdjoinRoot C)]
    (hC : C.Monic) (hsC : Squarefree C)
    (hWeil : ∀ P : polynomialPrimeFactor C, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot C) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot C} (hb : IsUnit b) (r : ℕ) :
    ‖reciprocalMonicShell C ψ b r‖≤
      (Nat.card F : ℝ)^((r : ℝ)-C.natDegree)+
        2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2) := by
  by_cases hr : C.natDegree≤ r
  · rw [reciprocalMonicShell_long hC hsC hψ hb hr,norm_mul,norm_pow,Complex.norm_natCast]
    have hp : (Nat.card F : ℝ)^(r-C.natDegree) = (Nat.card F : ℝ)^((r : ℝ)-C.natDegree) := by
      rw [←Real.rpow_natCast,Nat.cast_sub hr]
    apply (mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) (norm_complex_moebius_le_one C)).trans
    rw [hp]
    exact le_add_of_nonneg_right (by positivity)
  · exact (reciprocalMonicShell_short hC hsC hWeil hψ hb (lt_of_not_ge hr)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Type I inner-shell bound retaining coprimality with the original modulus C*N.
The number of omitted-factor divisors is the only inclusion-exclusion loss. -/
theorem reciprocalMonicShellCoprime_norm_le {C N : F[X]} [Fintype (AdjoinRoot C)]
    (hC : C.Monic) (hsC : Squarefree C) (hN : N.Monic) (hCN : IsCoprime C N)
    (hWeil : ∀ P : polynomialPrimeFactor C, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot C) ℂ} (hψ : ψ.IsPrimitive)
    {b : AdjoinRoot C} (hb : IsUnit b) (r : ℕ) :
    ‖reciprocalMonicShellCoprime C N ψ b r‖≤
      (Nat.card (monicDivisors N) : ℝ)*
        ((Nat.card F : ℝ)^((r : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2)) := by
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  let := (finite_monicDivisors hN.ne_zero).fintype
  rw [reciprocalMonicShellCoprime_inclusion hN hCN,tsum_fintype]
  calc
    _ ≤ ∑ _D : monicDivisors N,
        ((Nat.card F : ℝ)^((r : ℝ)-C.natDegree)+
          2^Fintype.card (polynomialPrimeFactor C)*(Nat.card F : ℝ)^((C.natDegree : ℝ)/2)) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro D _
      split_ifs with hr
      · rw [norm_mul]
        have hD : IsUnit (AdjoinRoot.mk C D.val) :=
          (polynomial_quotient_mk_isUnit_iff_isCoprime C D.val).mpr
            (hCN.of_isCoprime_of_dvd_right D.prop.2)
        have hs := reciprocalMonicShell_norm_le hC hsC hWeil hψ (hb.mul hD.ringInverse) (r-D.val.natDegree)
        have he : (Nat.card F : ℝ)^(((r-D.val.natDegree : ℕ) : ℝ)-C.natDegree) ≤
            (Nat.card F : ℝ)^((r : ℝ)-C.natDegree) := by
          apply Real.rpow_le_rpow_of_exponent_le hq
          exact sub_le_sub_right (by exact_mod_cast Nat.sub_le r D.val.natDegree) _
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_complex_moebius_le_one D.val)).trans
          (hs.trans (add_le_add he le_rfl))
      · simp only [norm_zero]
        positivity
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

end
end ChowlaAndTwinPrimeOverFqT
