module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact quotient-and-remainder partition of a bounded-degree polynomial interval. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- Division by a monic polynomial lowers a strict degree cutoff by its degree. -/
theorem degree_divByMonic_lt_tsub {U f : F[X]} (hU : U.Monic) {t : ℕ}
    (hf : f.degree < t) : (f /ₘ U).degree < (t - U.natDegree : ℕ) := by
  by_cases hq : f /ₘ U = 0
  · simp [hq]
  have hf0 : f ≠ 0 := fun h => hq (by simp [h])
  have hdeg : U.degree ≤ f.degree := le_of_not_gt (fun h =>
    hq ((divByMonic_eq_zero_iff hU).mpr h))
  have hle : U.natDegree ≤ f.natDegree := by
    simpa only [degree_eq_natDegree hU.ne_zero, degree_eq_natDegree hf0, Nat.cast_le] using hdeg
  have hft : f.natDegree < t := (natDegree_lt_iff_degree_lt hf0).mpr hf
  apply (natDegree_lt_iff_degree_lt hq).mp
  rw [natDegree_divByMonic _ hU]
  omega

/-- Reconstruction from a small remainder and a small quotient stays in the original interval. -/
theorem degree_remainder_add_mul_lt {U : F[X]} (hU : U.Monic) {t : ℕ}
    (ht : U.natDegree ≤ t) (r : degreeLT F U.natDegree) (s : degreeLT F (t-U.natDegree)) :
    (r.val + U * s.val).degree < t := by
  have hr : r.val.degree < t := (mem_degreeLT.mp r.prop).trans_le (by exact_mod_cast ht)
  have hs : (U * s.val).degree < t := by
    by_cases hs0 : s.val = 0
    · simp [hs0]
    apply (natDegree_lt_iff_degree_lt (mul_ne_zero hU.ne_zero hs0)).mp
    rw [natDegree_mul hU.ne_zero hs0]
    have hsdeg := (natDegree_lt_iff_degree_lt hs0).mpr (mem_degreeLT.mp s.prop)
    omega
  exact (degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hr, hs⟩)

/-- Bounded polynomials are exactly pairs of bounded remainders and quotients.
This includes unit moduli and the boundary where the quotient interval consists only of zero. -/
noncomputable def degreeLTResidueEquiv {U : F[X]} (hU : U.Monic) {t : ℕ}
    (ht : U.natDegree ≤ t) :
    degreeLT F t ≃ degreeLT F U.natDegree × degreeLT F (t-U.natDegree) where
  toFun f :=
    (⟨f.val %ₘ U, mem_degreeLT.mpr (by
      simpa only [degree_eq_natDegree hU.ne_zero] using degree_modByMonic_lt f.val hU)⟩,
      ⟨f.val /ₘ U, mem_degreeLT.mpr (degree_divByMonic_lt_tsub hU (mem_degreeLT.mp f.prop))⟩)
  invFun rs := ⟨rs.1.val + U * rs.2.val,
    mem_degreeLT.mpr (degree_remainder_add_mul_lt hU ht rs.1 rs.2)⟩
  left_inv f := Subtype.ext (modByMonic_add_div f.val U)
  right_inv rs := by
    have hr : rs.1.val.degree < U.degree := by
      simpa only [degree_eq_natDegree hU.ne_zero] using mem_degreeLT.mp rs.1.prop
    have he := div_modByMonic_unique (f := rs.1.val + U * rs.2.val)
      rs.2.val rs.1.val hU ⟨rfl, hr⟩
    exact Prod.ext (Subtype.ext he.2) (Subtype.ext he.1)

@[simp]
theorem degreeLTResidueEquiv_fst {U : F[X]} (hU : U.Monic) {t : ℕ}
    (ht : U.natDegree ≤ t) (f : degreeLT F t) :
    ((degreeLTResidueEquiv hU ht f).1 : F[X]) = f.val %ₘ U := rfl

@[simp]
theorem degreeLTResidueEquiv_snd {U : F[X]} (hU : U.Monic) {t : ℕ}
    (ht : U.natDegree ≤ t) (f : degreeLT F t) :
    ((degreeLTResidueEquiv hU ht f).2 : F[X]) = f.val /ₘ U := rfl

@[simp]
theorem degreeLTResidueEquiv_symm_apply {U : F[X]} (hU : U.Monic) {t : ℕ}
    (ht : U.natDegree ≤ t) (r : degreeLT F U.natDegree) (s : degreeLT F (t-U.natDegree)) :
    ((degreeLTResidueEquiv hU ht).symm (r, s) : F[X]) = r.val + U * s.val := rfl

/-- Product-index reindexing holds for any additive topological target and any coefficient field. -/
theorem tsum_degreeLT_eq_tsum_residue_prod {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {U : F[X]} (hU : U.Monic) {t : ℕ} (ht : U.natDegree ≤ t) (w : F[X] → E) :
    (∑' f : degreeLT F t, w f.val) =
      ∑' rs : degreeLT F U.natDegree × degreeLT F (t-U.natDegree), w (rs.1.val + U * rs.2.val) :=
  ((degreeLTResidueEquiv hU ht).symm.tsum_eq (fun f : degreeLT F t => w f.val)).symm

variable [Finite F]

private theorem degreeLT_residue_finite (n : ℕ) : Finite (degreeLT F n) :=
  Finite.of_equiv (Fin n → F) (degreeLTEquiv F n).toEquiv.symm

/-- Over a finite field, exact residue splitting is an iterated sum without extra topological assumptions. -/
theorem tsum_degreeLT_eq_tsum_residue {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {U : F[X]} (hU : U.Monic) {t : ℕ} (ht : U.natDegree ≤ t) (w : F[X] → E) :
    (∑' f : degreeLT F t, w f.val) =
      ∑' r : degreeLT F U.natDegree, ∑' s : degreeLT F (t-U.natDegree), w (r.val + U * s.val) := by
  let : Finite (degreeLT F U.natDegree) := degreeLT_residue_finite _
  let : Finite (degreeLT F (t-U.natDegree)) := degreeLT_residue_finite _
  let := Fintype.ofFinite (degreeLT F U.natDegree)
  let := Fintype.ofFinite (degreeLT F (t-U.natDegree))
  rw [tsum_degreeLT_eq_tsum_residue_prod hU ht]
  simp only [tsum_fintype, Fintype.sum_prod_type]

/-- Uniform bounds on inner residue sums lose exactly the number `q^deg U` of residues. -/
theorem norm_tsum_degreeLT_le_residue_bound {E : Type*} [SeminormedAddCommGroup E]
    {U : F[X]} (hU : U.Monic) {t : ℕ} (ht : U.natDegree ≤ t) (w : F[X] → E) {C : ℝ}
    (hC : ∀ r : degreeLT F U.natDegree,
      ‖∑' s : degreeLT F (t-U.natDegree), w (r.val + U * s.val)‖ ≤ C) :
    ‖∑' f : degreeLT F t, w f.val‖ ≤ (Nat.card F : ℝ)^U.natDegree * C := by
  let : Finite (degreeLT F U.natDegree) := degreeLT_residue_finite _
  let := Fintype.ofFinite (degreeLT F U.natDegree)
  rw [tsum_degreeLT_eq_tsum_residue hU ht, tsum_fintype]
  calc
    _ ≤ ∑ r : degreeLT F U.natDegree, C :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hC r)
    _ = (Nat.card F : ℝ)^U.natDegree * C := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        Nat.card_congr (degreeLTEquiv F U.natDegree).toEquiv, Nat.card_fun, Nat.card_fin,
        Nat.cast_pow]

end ChowlaAndTwinPrimeOverFqT
