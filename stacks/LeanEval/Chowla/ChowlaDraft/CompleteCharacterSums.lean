module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DegreeLTResidues
public import LeanEval.Chowla.ChowlaDraft.NormResultant
public import LeanEval.Chowla.ChowlaDraft.ShortCharacterSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Complete and long-interval quadratic character sums

Quadratic character sums over intervals at least as long as the modulus degree vanish for nonprincipal characters; so the conditional short-character estimates hold at all interval lengths (`quadratic_short_character_bound_*_all`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial

variable {F : Type*} [Field F] [Fintype F]

private theorem complete_degreeLT_finite (t : ℕ) : Finite (Polynomial.degreeLT F t) :=
  Finite.of_equiv (Fin t → F) (Polynomial.degreeLTEquiv F t).toEquiv.symm

/-- A complete interval of degree equal to the modulus degree has zero sum for any
nonprincipal integer-valued character, including a translated interval. -/
theorem quadraticShortCharacterSum_natDegree_eq_zero (E : F[X]) (hE : E.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hne : χ ≠ 1) (a : F[X]) :
    quadraticShortCharacterSum F E χ a E.natDegree = 0 := by
  let e : Polynomial.degreeLT F E.natDegree ≃ (F[X] ⧸ Ideal.span {E}) :=
    (AdjoinRoot.degreeLTEquiv hE).toEquiv
  let : Finite (Polynomial.degreeLT F E.natDegree) := complete_degreeLT_finite _
  let : Finite (F[X] ⧸ Ideal.span {E}) := Finite.of_equiv _ e
  let := Fintype.ofFinite (F[X] ⧸ Ideal.span {E})
  let π := Ideal.Quotient.mk (Ideal.span {E})
  calc
    quadraticShortCharacterSum F E χ a E.natDegree =
        ∑' x : F[X] ⧸ Ideal.span {E}, χ (π a+x) := by
      unfold quadraticShortCharacterSum
      simp only [map_add]
      exact e.tsum_eq (fun x ↦ χ (π a+x))
    _ = ∑' x : F[X] ⧸ Ideal.span {E}, χ x := (Equiv.addLeft (π a)).tsum_eq χ
    _ = 0 := by rw [tsum_fintype, MulChar.sum_eq_zero_of_ne_one hne]

/-- Larger degree intervals are uniform repetitions of the complete residue sum. -/
theorem quadraticShortCharacterSum_eq_card_mul (E : F[X]) (hE : E.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (a : F[X]) (t : ℕ) (ht : E.natDegree ≤ t) :
    quadraticShortCharacterSum F E χ a t =
      (Nat.card F : ℤ)^(t-E.natDegree) * quadraticShortCharacterSum F E χ a E.natDegree := by
  let : Finite (Polynomial.degreeLT F E.natDegree) := complete_degreeLT_finite _
  let : Finite (Polynomial.degreeLT F (t-E.natDegree)) := complete_degreeLT_finite _
  let := Fintype.ofFinite (Polynomial.degreeLT F E.natDegree)
  let := Fintype.ofFinite (Polynomial.degreeLT F (t-E.natDegree))
  let π := Ideal.Quotient.mk (Ideal.span {E})
  have hEzero : π E = 0 := (Ideal.Quotient.eq_zero_iff_dvd E E).mpr dvd_rfl
  have hres (r : Polynomial.degreeLT F E.natDegree)
      (s : Polynomial.degreeLT F (t-E.natDegree)) :
      χ (π (a+(r.val+E*s.val))) = χ (π (a+r.val)) := by
    simp only [map_add, map_mul, hEzero, zero_mul, add_zero]
  unfold quadraticShortCharacterSum
  rw [tsum_degreeLT_eq_tsum_residue hE ht (fun f ↦ χ (π (a+f)))]
  simp_rw [hres]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  congr 1
  rw [← Nat.card_eq_fintype_card,
    Nat.card_congr (Polynomial.degreeLTEquiv F (t-E.natDegree)).toEquiv,
    Nat.card_fun, Nat.card_fin, Nat.cast_pow]

/-- Every interval at least as long as the modulus degree has zero nonprincipal
character sum. Neither squarefreeness nor quadraticity is needed. -/
theorem quadraticShortCharacterSum_eq_zero_of_natDegree_le (E : F[X]) (hE : E.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hne : χ ≠ 1) (a : F[X])
    (t : ℕ) (ht : E.natDegree ≤ t) : quadraticShortCharacterSum F E χ a t = 0 := by
  rw [quadraticShortCharacterSum_eq_card_mul E hE χ a t ht,
    quadraticShortCharacterSum_natDegree_eq_zero E hE χ hne a, mul_zero]

/-- The long-interval conditional estimate holds without any upper bound on interval length. -/
theorem quadratic_short_character_bound_long_all (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t : ℕ) (hmt : η*(E.natDegree : ℝ) ≤ t) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(t : ℝ)) := by
  by_cases ht : t ≤ E.natDegree
  · exact quadratic_short_character_bound_long hbound hη hscale E hE hs χ hχ hne a t ht hmt
  · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le E hE χ hne a t (by omega), norm_zero]
    positivity

/-- The shorter-interval conditional estimate holds at all lengths. -/
theorem quadratic_short_character_bound_short_all (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (htm : (t : ℝ) ≤ η*(E.natDegree : ℝ))
    (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ)) := by
  by_cases ht : t ≤ E.natDegree
  · exact quadratic_short_character_bound_short hbound hη hη1 hscale
      E hE hs χ hχ hne a t T ht htm hmT
  · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le E hE χ hne a t (by omega), norm_zero]
    positivity

/-- The combined conditional estimate after residue restriction, at every interval length. -/
theorem quadratic_short_character_bound_of_le_all (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) (t T : ℕ) (htT : t ≤ T) (hmT : η*(E.natDegree : ℝ) ≤ T) :
    ‖quadraticShortCharacterSum F E χ a t‖ ≤
      (Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ)) := by
  by_cases ht : t ≤ E.natDegree
  · exact quadratic_short_character_bound_of_le hbound hη hη1 hβ hscale
      E hE hs χ hχ hne a t T ht htT hmT
  · rw [quadraticShortCharacterSum_eq_zero_of_natDegree_le E hE χ hne a t (by omega), norm_zero]
    positivity

/-- Both Corollary 2.7 clauses at all lengths, with the full parameter hypotheses. -/
theorem quadratic_short_character_corollary_all (hbound : QuadraticShortCharacterBound F)
    {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (_hβ0 : 0 < β) (_hβ1 : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (E : F[X]) (hE : E.Monic) (hs : Squarefree E)
    (χ : MulChar (F[X] ⧸ Ideal.span {E}) ℤ) (hχ : χ.IsQuadratic) (hne : χ ≠ 1)
    (a : F[X]) :
    (∀ t : ℕ, η*(E.natDegree : ℝ) ≤ t →
      ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(t : ℝ))) ∧
    (∀ t T : ℕ, (t : ℝ) ≤ η*(E.natDegree : ℝ) → η*(E.natDegree : ℝ) ≤ T →
      ‖quadraticShortCharacterSum F E χ a t‖ ≤
        (Real.sqrt (Nat.card F)+1)*(Nat.card F : ℝ)^((1-β)*(T : ℝ))) := by
  exact ⟨fun t hmt ↦ quadratic_short_character_bound_long_all hbound hη hscale
    E hE hs χ hχ hne a t hmt,
    fun t T htm hmT ↦ quadratic_short_character_bound_short_all hbound hη hη1 hscale
      E hE hs χ hχ hne a t T htm hmT⟩

end ChowlaAndTwinPrimeOverFqT
