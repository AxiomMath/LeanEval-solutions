
import Mathlib
import LeanEval.Chowla.ChowlaDraft.QuadraticConductorFactorization
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormCharacter
import LeanEval.Chowla.ChowlaDraft.ShortInterval.Betti

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Assembly of Sawin–Shusterman, Theorem 2.1 for quadratic characters

Reduces `quadraticShortCharacterSum_le` to `exists_betti_bound` (Betti.lean): the short character sum is
rewritten as a sum over `v : Fin t → F` of `quadraticChar` of the norm polynomials, the cohomological
bound controls it, and `weighted_betti_le` evaluates the resulting weighted sum of Betti numbers.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- The norm of a residue modulo a squarefree monic `D` is nonzero iff the residue is a unit. -/
theorem norm_mk_ne_zero_iff (hF : ringChar F ≠ 2) {D : F[X]} (hD : D.Monic) (hs : Squarefree D)
    (f : F[X]) :
    Algebra.norm F (Ideal.Quotient.mk (Ideal.span {D}) f) ≠ 0 ↔ IsCoprime D f := by
  have h := primitive_quadratic_eq_quadraticChar_norm hF hD hs (quotientJacobi_isQuadratic hD)
    (quotientJacobi_squarefree_primitive hF hD hs) f
  rw [← isUnit_mk_iff_isCoprime hD f]
  constructor
  · intro hn
    by_contra hnu
    have h0 := MulChar.map_nonunit (quotientJacobi hD) hnu
    rw [h, quadraticChar_eq_zero_iff] at h0
    exact hn h0
  · intro hu hn
    obtain ⟨u, hu⟩ := hu
    have h1 : quotientJacobi hD (Ideal.Quotient.mk (Ideal.span {D}) f) = 0 := by
      rw [h, hn]; simp
    have h2 := congrArg (quotientJacobi hD) (u.mul_inv)
    rw [hu, map_mul, h1, map_one] at h2
    simp at h2

/-- A polynomial of degree `< t` is the sum of its first `t` monomials. -/
theorem eq_sum_fin_of_mem_degreeLT {t : ℕ} {s : F[X]} (hs : s ∈ degreeLT F t) :
    s = ∑ i : Fin t, C (s.coeff i) * Polynomial.X ^ (i : ℕ) := by
  by_cases h0 : s = 0
  · simp [h0]
  have hlt : s.natDegree < t := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hs)
  conv_lhs => rw [as_sum_range' s t hlt]
  rw [Finset.sum_range (fun i => monomial i (s.coeff i))]
  simp [C_mul_X_pow_eq_monomial]

/-- Reindexing the sum over the interval `degreeLT F t` by coefficient vectors. -/
theorem tsum_degreeLT_eq_sum_fin (t : ℕ) (g : F[X] → ℤ) (a : F[X]) :
    ∑' s : degreeLT F t, g (a + s.val) = ∑ v : Fin t → F, g (a + ∑ i : Fin t, C (v i) * Polynomial.X ^ (i : ℕ)) := by
  letI : Fintype (degreeLT F t) := Fintype.ofEquiv _ (degreeLTEquiv F t).toEquiv.symm
  rw [tsum_fintype]
  refine Fintype.sum_equiv (degreeLTEquiv F t).toEquiv _ _ (fun s => ?_)
  congr 1
  congr 1
  exact eq_sum_fin_of_mem_degreeLT s.2

/-- Pointwise form of the character: Jacobi symbol of the active conductor times the principal character
of the inactive modulus, in terms of norms. -/
theorem apply_eq_ite_quadraticChar_norm (hF : ringChar F ≠ 2) {E : F[X]} (hE : E.Monic)
    (hs : Squarefree E) {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ} (hχ : χ.IsQuadratic) (f : F[X]) :
    χ (Ideal.Quotient.mk (Ideal.span {E}) f) =
      if Algebra.norm F (Ideal.Quotient.mk (Ideal.span {quadraticInactiveModulus hE hs χ}) f) ≠ 0 then
        quadraticChar F (Algebra.norm F
          (Ideal.Quotient.mk (Ideal.span {quadraticActiveConductor hE hs χ}) f)) else 0 := by
  have hsp := quadratic_conductor_squarefree_coprime hE hs χ
  rw [quadratic_conductor_factorization hF hE hs hχ f,
    primitive_quadratic_eq_quadraticChar_norm hF (quadraticActiveConductor_monic hE hs χ) hsp.1
      (quotientJacobi_isQuadratic _) (quadratic_conductor_primitive hF hE hs χ) f]
  have hnz := norm_mk_ne_zero_iff hF (quadraticInactiveModulus_monic hE hs χ) hsp.2.1 f
  by_cases hc : IsCoprime (quadraticInactiveModulus hE hs χ) f
  · rw [if_pos (hnz.mpr hc), MulChar.one_apply ((isUnit_mk_iff_isCoprime (quadraticInactiveModulus_monic hE hs χ) f).mpr hc),
      mul_one]
  · rw [if_neg (fun h => hc (hnz.mp h)), MulChar.map_nonunit (1 : MulChar (F[X] ⧸ Ideal.span {quadraticInactiveModulus hE hs χ}) ℤ) (by
      rwa [isUnit_mk_iff_isCoprime (quadraticInactiveModulus_monic hE hs χ) f]), mul_zero]

/-- A multiplicative character modulo `1` is trivial. -/
theorem natDegree_pos_of_mulChar_ne_one {E : F[X]} (hE : E.Monic)
    {χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ} (hne : χ ≠ 1) : 0 < E.natDegree := by
  by_contra h0
  have hE1 : E = 1 := hE.natDegree_eq_zero.mp (by omega)
  subst hE1
  have : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) := by
    rw [Ideal.span_singleton_one]
    infer_instance
  exact hne (MulChar.ext fun x => by rw [Subsingleton.elim x 1]; simp)

/-- **Sawin–Shusterman, Theorem 2.1** for primitive quadratic characters (assembled from `exists_betti_bound`). -/
theorem quadraticShortCharacterSum_le_aux (hF : ringChar F ≠ 2) {E : F[X]} (hE : E.Monic)
    (hs : Squarefree E) (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (hprim : SquarefreeQuotientPrimitive hE hs χ) (a : F[X]) (t : ℕ) (ht : t ≤ E.natDegree) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      2 * (Real.sqrt (Nat.card F) + 1) * ((E.natDegree - 1).choose t : ℝ) *
        (Nat.card F : ℝ) ^ ((t : ℝ) / 2) := by
  have hsum : quadraticShortCharacterSum F E χ a t =
      ∑ v : Fin t → F, quadraticChar F (MvPolynomial.eval v (intervalNormPoly E a t)) := by
    unfold quadraticShortCharacterSum
    rw [tsum_degreeLT_eq_sum_fin t (fun f => χ (Ideal.Quotient.mk (Ideal.span {E}) f)) a]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [primitive_quadratic_eq_quadraticChar_norm hF hE hs hχ hprim, eval_intervalNormPoly hE]
  obtain ⟨β, hβ, hle⟩ := exists_betti_bound hF hE hs (natDegree_pos_of_mulChar_ne_one hE hne) a t ht
  rw [hsum, ← Int.norm_cast_real]
  have hq : (Nat.card F : ℝ) = Fintype.card F := by simp
  rw [hq]
  refine hle.trans ?_
  have := weighted_betti_le (q := (Fintype.card F : ℝ)) (by positivity) β hβ
  push_cast at this
  linarith

end ChowlaAndTwinPrimeOverFqT
