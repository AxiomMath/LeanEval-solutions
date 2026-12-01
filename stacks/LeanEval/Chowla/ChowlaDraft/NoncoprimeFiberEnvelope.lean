import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiberSumBounds
import LeanEval.Chowla.ChowlaDraft.MobiusBounds
import LeanEval.Chowla.ChowlaDraft.NoncoprimeOverlap
import LeanEval.Chowla.ChowlaDraft.PrincipalDerivativeLabels

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Fiber envelope bound for noncoprime affine Möbius sums

Bounds the norm of the sum over monic polynomials of the noncoprime affine Möbius contribution by a fiber envelope, first under a decay hypothesis and then from `QuadraticShortCharacterBound`.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- A finite affine correlation is bounded by the large-overlap and principal-support
label counts plus a uniform good-fiber term. The pair set contains every distinct
pair, and may contain additional pairs. Numerical exceptional-set estimates and the
deep short-character estimate remain separate inputs. -/
theorem norm_tsum_monic_noncoprime_affine_le_fiber_envelope_of_decay {η β C : ℝ} (hC : 0 ≤ C)
    (hdecay : QuadraticCharacterDecay F η β C) (hp : Odd p) (hη : 0 ≤ η)
    (i₀ : ι) (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (Bfix a M : ι → F[X]) (hBfix : ∀ i, (Bfix i).Monic)
    (hsBfix : ∀ i, Squarefree (Bfix i)) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (L J : ℕ) (hJ : ∑ i, (Bfix i).natDegree ≤ J)
    (hL : L+J ≤ (d+p-1)/p)
    (hm : ∀ v : monicDerivativeSet F d,
      (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ ((d+p-1)/p : ℕ)) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (Bfix i*(a i+f.val*M i))‖ ≤
      ((Nat.card {v : monicDerivativeSet F d //
          L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) +
        Nat.card (principalDerivativeLabels d (M i₀)
          ((∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))*∏ i, Bfix i)
          (rationalDerivNumerator (a i₀) (M i₀)))) * (Nat.card F : ℝ)^((d+p-1)/p) +
      (Nat.card (monicDerivativeSet F d) : ℝ) *
        ((Nat.card F : ℝ)^(L+J) * (C *
          (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))) := by
  let Q := (∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))*∏ i, Bfix i
  let U₀ : monicDerivativeSet F d → F[X] := fun v => derivativeOverlapModulus s a M v.val
  let U : monicDerivativeSet F d → F[X] := fun v => noncoprimeOverlapModulus s Bfix a M v.val
  let Large : Set (monicDerivativeSet F d) := {v | L ≤ (U₀ v).natDegree}
  let Pr := principalDerivativeLabels d (M i₀) Q (rationalDerivNumerator (a i₀) (M i₀))
  let Bad : monicDerivativeSet F d → Prop := fun v => v ∈ Large ∨ v ∈ Pr
  let B := (Nat.card F : ℝ)^(L+J) * (C *
    (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hgood (v : monicDerivativeSet F d) (hv : ¬Bad v) :
      ‖∑' r : degreeLT F ((d+p-1)/p),
        ∏ i, moebius (Bfix i*(a i+((monicDerivativeRepresentative d v : F[X])+(r : F[X])^p)*M i))‖ ≤ B := by
    obtain ⟨hsmall, hpr⟩ := not_or.mp hv
    have hU := noncoprimeOverlapModulus_properties s Bfix a M hBfix hsBfix v.val
    have hUL : (U v).natDegree ≤ L+J := hU.2.2.2.2.trans
      (Nat.add_le_add (Nat.lt_of_not_ge hsmall).le hJ)
    have hpair := pairwise_isCoprime_noncoprimeOverlapResidualSupport s hs Bfix a M hBfix hsBfix v.val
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
      have hUQ : U v ∣ Q := by
        exact (polynomialRadical_dvd _).trans (mul_dvd_mul
          (derivativeOverlapModulus_dvd_prod_cross s a M v.val) dvd_rfl)
      exact ⟨hne, hdiv.trans (mul_dvd_mul_left _ hUQ)⟩
    apply norm_tsum_noncoprime_moebius_product_good_fiber_of_decay hC hdecay hp
      i₀ Bfix a M hBfix hsBfix ha hM hcop d hd hgap v (U v) hU.1
      hpair (L+J) ((d+p-1)/p) hUL hL le_rfl _ hnot
    intro hDall
    apply le_trans _ (hm v hDall)
    apply mul_le_mul_of_nonneg_left _ hη
    exact_mod_cast natDegree_prod_noncoprimeOverlapResidualSupport_le s Bfix a M hBfix hsBfix v.val
  have hnorm (f : F[X]) : ‖∏ i, moebius (Bfix i*(a i+f*M i))‖ ≤ 1 := by
    calc
      _ ≤ ∏ i, ‖moebius (Bfix i*(a i+f*M i))‖ := Finset.norm_prod_le _ _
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
    (fun f => ∏ i, moebius (Bfix i*(a i+f*M i))) hnorm Bad B hgood
  apply hb.trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbadcard) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgoodcard) hB

/-- Original API with unchanged hypotheses and prefactor. -/
theorem norm_tsum_monic_noncoprime_affine_le_fiber_envelope (hbound : QuadraticShortCharacterBound F)
    (hp : Odd p) {η β : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hβ : β < 1/2)
    (hscale : Real.exp 1 / η ≤ (Nat.card F : ℝ)^((1 : ℝ)/2-β))
    (i₀ : ι) (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (Bfix a M : ι → F[X]) (hBfix : ∀ i, (Bfix i).Monic)
    (hsBfix : ∀ i, Squarefree (Bfix i)) (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    (hcop : ∀ i, IsCoprime (M i) (a i))
    (d : ℕ) (hd : 0 < d) (hgap : ∀ i, (a i).natDegree ≠ d+(M i).natDegree)
    (L J : ℕ) (hJ : ∑ i, (Bfix i).natDegree ≤ J)
    (hL : L+J ≤ (d+p-1)/p)
    (hm : ∀ v : monicDerivativeSet F d,
      (∀ i, affineDerivNumerator (a i) (M i) v.val ≠ 0) →
      η*((∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v.val) (M i))
          (derivativeOverlapModulus s a M v.val)).natDegree : ℝ) ≤ ((d+p-1)/p : ℕ)) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, ∏ i, moebius (Bfix i*(a i+f.val*M i))‖ ≤
      ((Nat.card {v : monicDerivativeSet F d //
          L ≤ (derivativeOverlapModulus s a M v.val).natDegree} : ℝ) +
        Nat.card (principalDerivativeLabels d (M i₀)
          ((∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2))*∏ i, Bfix i)
          (rationalDerivNumerator (a i₀) (M i₀)))) * (Nat.card F : ℝ)^((d+p-1)/p) +
      (Nat.card (monicDerivativeSet F d) : ℝ) *
        ((Nat.card F : ℝ)^(L+J) * ((Real.sqrt (Nat.card F)+1) *
          (Nat.card F : ℝ)^((1-β)*(((d+p-1)/p : ℕ) : ℝ)))) := by
  exact norm_tsum_monic_noncoprime_affine_le_fiber_envelope_of_decay (by positivity)
    (quadraticCharacterDecay_of_shortCharacterBound hbound hη hη1 hβ hscale) hp hη.le
    i₀ s hs Bfix a M hBfix hsBfix ha hM hcop d hd hgap L J hJ hL hm

end ChowlaAndTwinPrimeOverFqT
