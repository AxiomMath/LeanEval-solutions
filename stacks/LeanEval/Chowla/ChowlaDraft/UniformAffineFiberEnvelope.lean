import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiberSumBounds
import LeanEval.Chowla.ChowlaDraft.GenericAffineGoodFiber
import LeanEval.Chowla.ChowlaDraft.MobiusBounds
import LeanEval.Chowla.ChowlaDraft.PrincipalDerivativeLabels

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-!
# Envelope for finite affine correlations

A finite affine correlation is bounded by large-overlap and principal-support label counts plus a uniform good-fiber term, after removing the lcm of the selected overlaps.
-/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

omit [Fintype F] [Fintype ι] in
/-- Removing the lcm of all selected pair overlaps leaves pairwise coprime supports. -/
theorem pairwise_isCoprime_derivativeOverlap_residual
    (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (a M : ι → F[X]) (v : F[X]) :
    Pairwise (fun i j => IsCoprime
      (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i))
          (derivativeOverlapModulus s a M v))
      (derivativeSupport (affineDerivNumerator (a j) (M j) v) (M j) /
        gcd (derivativeSupport (affineDerivNumerator (a j) (M j) v) (M j))
          (derivativeOverlapModulus s a M v))) := by
  intro i j hij
  apply isCoprime_residual_moduli (squarefree_derivativeSupport _ _)
  unfold derivativeOverlapModulus
  exact @Finset.dvd_lcm F[X] (ι × ι) _ polynomialNormalizedGCDMonoid s
    (fun ij : ι × ι =>
    gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) v) (M ij.1))
      (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) v) (M ij.2)))
    (i,j) (hs i j hij)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A finite affine correlation is bounded by the large-overlap and principal-support
label counts plus a uniform good-fiber term. The pair set contains every distinct
pair, and may contain additional pairs. Numerical exceptional-set estimates and the
deep short-character estimate remain separate inputs. -/
theorem norm_tsum_monic_affine_le_fiber_envelope_of_decay {η β C : ℝ} (hC : 0 ≤ C)
    (hdecay : QuadraticCharacterDecay F η β C) (hp : Odd p)
    (i₀ : ι) (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (a M : ι → F[X]) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (L : ℕ) (hL : L ≤ (d+p-1)/p)
    (hm : ∀ v : monicDerivativeSet F d,
      (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ ((d+p-1)/p : ℕ)) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
      ((Nat.card {v : monicDerivativeSet F d //
          L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) +
        Nat.card (principalDerivativeLabels d (M i₀)
          (∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))
          (rationalDerivNumerator (a i₀) (M i₀)))) * (Nat.card F : ℝ)^((d+p-1)/p) +
      (Nat.card (monicDerivativeSet F d) : ℝ) *
        ((Nat.card F : ℝ)^L * (C *
          (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))) := by
  let Q := ∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2)
  let U : monicDerivativeSet F d → F[X] := fun v => derivativeOverlapModulus s a M v.val
  let Large : Set (monicDerivativeSet F d) := {v | L ≤ (U v).natDegree}
  let Pr := principalDerivativeLabels d (M i₀) Q (rationalDerivNumerator (a i₀) (M i₀))
  let Bad : monicDerivativeSet F d → Prop := fun v => v ∈ Large ∨ v ∈ Pr
  let B := (Nat.card F : ℝ)^L * (C *
    (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq1 : (1 : ℝ) ≤ Nat.card F := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.card_pos (α := F)))
  have hgood (v : monicDerivativeSet F d) (hv : ¬Bad v) :
      ‖∑' r : degreeLT F ((d+p-1)/p),
        ∏ i, moebius (a i+((monicDerivativeRepresentative d v : F[X])+(r : F[X])^p)*M i)‖ ≤ B := by
    obtain ⟨hsmall, hpr⟩ := not_or.mp hv
    have hUL : (U v).natDegree ≤ L := (Nat.lt_of_not_ge hsmall).le
    have hpair : Pairwise (fun i j => IsCoprime
        (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
          gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i)) (U v))
        (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j) /
          gcd (derivativeSupport (affineDerivNumerator (a j) (M j) v.val) (M j)) (U v))) :=
      pairwise_isCoprime_derivativeOverlap_residual s hs a M v.val
    have hnot : ¬ (affineDerivNumerator (a i₀) (M i₀) v.val ≠ 0 ∧
        oddRadical (affineDerivNumerator (a i₀) (M i₀) v.val) ∣ M i₀*U v) := by
      intro ⟨hne, hdiv⟩
      apply hpr
      change rationalDerivNumerator (a i₀) (M i₀)+v.val*(M i₀)^2 ≠ 0 ∧
        oddRadical (rationalDerivNumerator (a i₀) (M i₀)+v.val*(M i₀)^2) ∣ M i₀*Q
      have heq : rationalDerivNumerator (a i₀) (M i₀)+v.val*(M i₀)^2 =
          affineDerivNumerator (a i₀) (M i₀) v.val := by
        unfold affineDerivNumerator
        ring
      rw [heq]
      exact ⟨hne, hdiv.trans (mul_dvd_mul_left _ (derivativeOverlapModulus_dvd_prod_cross s a M v.val))⟩
    have hb := norm_tsum_moebius_product_good_fiber_generic_of_decay hC hdecay hp
      i₀ a M ha hM hcop d hd hgap v (U v) (monic_derivativeOverlapModulus s a M v.val)
      hpair ((d+p-1)/p) (hUL.trans hL) (Nat.sub_le _ _) (hm v) hnot
    exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hUL) (by positivity))
  have hnorm (f : F[X]) : ‖∏ i, moebius (a i+f*M i)‖ ≤ 1 := by
    calc
      _ ≤ ∏ i, ‖moebius (a i+f*M i)‖ := Finset.norm_prod_le _ _
      _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => Submission.ChowlaAndTwinPrimeOverFqT.norm_moebius_le_one _)
  have hbadcard : Nat.card {v : monicDerivativeSet F d // Bad v} ≤ Nat.card Large+Nat.card Pr := by
    change Nat.card (Large ∪ Pr : Set (monicDerivativeSet F d)) ≤ Nat.card Large+Nat.card Pr
    simp only [Nat.card_coe_set_eq]
    exact Set.ncard_union_le _ _
  have hgoodcard : Nat.card {v : monicDerivativeSet F d // ¬Bad v} ≤
      Nat.card (monicDerivativeSet F d) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb := norm_tsum_monicDegree_le_exceptional_fibers (p := p) d
    (fun f => ∏ i, moebius (a i+f*M i)) hnorm Bad B hgood
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbadcard) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgoodcard) hB

/-- The original envelope API with its original prefactor. -/
theorem norm_tsum_monic_affine_le_fiber_envelope (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (i₀ : ι) (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (a M : ι → F[X]) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (L : ℕ) (hL : L ≤ (d+p-1)/p)
    (hm : ∀ v : monicDerivativeSet F d,
      (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ ((d+p-1)/p : ℕ)) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (a i+f.val*M i)‖ ≤
      ((Nat.card {v : monicDerivativeSet F d //
          L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) +
        Nat.card (principalDerivativeLabels d (M i₀)
          (∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))
          (rationalDerivNumerator (a i₀) (M i₀)))) * (Nat.card F : ℝ)^((d+p-1)/p) +
      (Nat.card (monicDerivativeSet F d) : ℝ) *
        ((Nat.card F : ℝ)^L * ((Real.sqrt (Nat.card F)+1) *
          (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))) := by
  exact norm_tsum_monic_affine_le_fiber_envelope_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale) hp
    i₀ s hs a M ha hM hcop d hd hgap L hL hm

end ChowlaAndTwinPrimeOverFqT
