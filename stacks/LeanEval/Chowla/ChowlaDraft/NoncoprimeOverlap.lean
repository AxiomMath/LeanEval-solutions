import Mathlib
import LeanEval.Chowla.ChowlaDraft.NoncoprimeGoodFiber

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Adding fixed common-factor supports to the derivative overlap modulus. -/

namespace ChowlaAndTwinPrimeOverFqT

open _root_.Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- A divisor coprime to the removed factor survives gcd division. -/
theorem dvd_div_gcd_of_dvd_of_isCoprime_right {Q R M : F[X]} (hR : R ≠ 0)
    (hQR : Q ∣ R) (hQM : IsCoprime Q M) : Q ∣ R / gcd R M := by
  have hc : IsCoprime Q (gcd R M) :=
    hQM.of_isCoprime_of_dvd_right (gcd_dvd_right R M)
  apply hc.dvd_of_dvd_mul_left
  rwa [EuclideanDomain.mul_div_cancel' (gcd_ne_zero_of_left hR) (gcd_dvd_left R M)]

/-- Once the extra common factor and the old overlap are removed, the inflated
residual support divides the original residual support. This includes `D=0`. -/
theorem noncoprimeResidualSupport_dvd_of_overlap_dvd {B U₀ U : F[X]}
    (hB : B.Monic) (hsB : Squarefree B) (D M : F[X])
    (hBU : B ∣ U) (hU₀U : U₀ ∣ U) :
    noncoprimeDerivativeSupport B D M / gcd (noncoprimeDerivativeSupport B D M) U ∣
      derivativeSupport D M / gcd (derivativeSupport D M) U₀ := by
  let R := noncoprimeFiberFullModulus B D
  let E := noncoprimeDerivativeSupport B D M
  let Q := E / gcd E U
  have hR := noncoprimeFiberFullModulus_properties hB hsB D
  have hE : E.Monic := monic_div_gcd hR.1
  have hsE : Squarefree E := squarefree_div_gcd hR.2
  have hQE : Q ∣ E := EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left E U)
  have hER : E ∣ R := EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left R M)
  have hQU : IsCoprime Q U := isCoprime_div_gcd_of_squarefree hE.ne_zero hsE
  have hQM : IsCoprime Q M :=
    (isCoprime_div_gcd_of_squarefree hR.1.ne_zero hR.2).of_isCoprime_of_dvd_left hQE
  have hRdiv : R ∣ polynomialRadical D * B := by
    dsimp only [R, noncoprimeFiberFullModulus]
    rw [polynomialRadical_normalize]
    exact mul_dvd_mul dvd_rfl (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left B _))
  have hQrad : Q ∣ polynomialRadical D :=
    (hQU.of_isCoprime_of_dvd_right hBU).dvd_of_dvd_mul_right ((hQE.trans hER).trans hRdiv)
  have hQold : Q ∣ derivativeSupport D M :=
    dvd_div_gcd_of_dvd_of_isCoprime_right (monic_polynomialRadical D).ne_zero hQrad hQM
  exact dvd_div_gcd_of_dvd_of_isCoprime_right (monic_derivativeSupport D M).ne_zero
    hQold (hQU.of_isCoprime_of_dvd_right hU₀U)

variable {ι : Type*} [Fintype ι]

/-- Adjoin all fixed common-factor supports without retaining repeated prime factors. -/
noncomputable def augmentedOverlapModulus (U₀ : F[X]) (B : ι → F[X]) : F[X] :=
  polynomialRadical (U₀ * ∏ i, B i)

/-- The augmented overlap contains the old overlap and every common factor;
its degree costs at most the sum of the common-factor degrees. -/
theorem augmentedOverlapModulus_properties {U₀ : F[X]} (hU₀ : U₀.Monic)
    (hsU₀ : Squarefree U₀) (B : ι → F[X]) (hB : ∀ i, (B i).Monic)
    (hsB : ∀ i, Squarefree (B i)) :
    (augmentedOverlapModulus U₀ B).Monic ∧ Squarefree (augmentedOverlapModulus U₀ B) ∧
      U₀ ∣ augmentedOverlapModulus U₀ B ∧ (∀ i, B i ∣ augmentedOverlapModulus U₀ B) ∧
      (augmentedOverlapModulus U₀ B).natDegree ≤ U₀.natDegree + ∑ i, (B i).natDegree := by
  have hp : (∏ i, B i).Monic := monic_prod_of_monic _ _ (fun i _ => hB i)
  have hprod : U₀ * ∏ i, B i ≠ 0 := (hU₀.mul hp).ne_zero
  refine ⟨monic_polynomialRadical _, squarefree_polynomialRadical _, ?_, ?_, ?_⟩
  · exact squarefree_dvd_polynomialRadical_of_dvd hsU₀ hprod (dvd_mul_right U₀ _)
  · intro i
    exact squarefree_dvd_polynomialRadical_of_dvd (hsB i) hprod
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem B (Finset.mem_univ i)) _)
  · have hdeg := natDegree_polynomialRadical_le hprod
    rw [natDegree_mul hU₀.ne_zero hp.ne_zero,
      natDegree_prod_of_monic _ _ (fun i _ => hB i)] at hdeg
    exact hdeg

/-- The fiber overlap with the fixed common-factor supports adjoined. -/
noncomputable def noncoprimeOverlapModulus (s : Finset (ι × ι))
    (B a M : ι → F[X]) (v : F[X]) : F[X] :=
  augmentedOverlapModulus (derivativeOverlapModulus s a M v) B

/-- Every fiber has a monic squarefree augmented overlap with an additive fixed degree cost. -/
theorem noncoprimeOverlapModulus_properties (s : Finset (ι × ι))
    (B a M : ι → F[X]) (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i))
    (v : F[X]) :
    (noncoprimeOverlapModulus s B a M v).Monic ∧
      Squarefree (noncoprimeOverlapModulus s B a M v) ∧
      derivativeOverlapModulus s a M v ∣ noncoprimeOverlapModulus s B a M v ∧
      (∀ i, B i ∣ noncoprimeOverlapModulus s B a M v) ∧
      (noncoprimeOverlapModulus s B a M v).natDegree ≤
        (derivativeOverlapModulus s a M v).natDegree + ∑ i, (B i).natDegree :=
  augmentedOverlapModulus_properties (monic_derivativeOverlapModulus s a M v)
    (squarefree_derivativeOverlapModulus s a M v) B hB hsB

/-- Each new residual divides the corresponding old overlap residual, including zero numerators. -/
theorem noncoprimeOverlapResidualSupport_dvd (s : Finset (ι × ι))
    (B a M : ι → F[X]) (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i))
    (v : F[X]) (i : ι) :
    noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i))
          (noncoprimeOverlapModulus s B a M v) ∣
      derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i))
          (derivativeOverlapModulus s a M v) := by
  have h := noncoprimeOverlapModulus_properties s B a M hB hsB v
  exact noncoprimeResidualSupport_dvd_of_overlap_dvd (hB i) (hsB i)
    (affineDerivNumerator (a i) (M i) v) (M i) (h.2.2.2.1 i) h.2.2.1

/-- Removing the augmented overlap leaves pairwise coprime inflated supports. -/
theorem pairwise_isCoprime_noncoprimeOverlapResidualSupport
    (s : Finset (ι × ι)) (hs : ∀ i j, i ≠ j → (i,j) ∈ s)
    (B a M : ι → F[X]) (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i))
    (v : F[X]) :
    Pairwise (fun i j => IsCoprime
      (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i))
          (noncoprimeOverlapModulus s B a M v))
      (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v) (M j) /
        gcd (noncoprimeDerivativeSupport (B j) (affineDerivNumerator (a j) (M j) v) (M j))
          (noncoprimeOverlapModulus s B a M v))) := by
  intro i j hij
  have hold : IsCoprime
      (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i))
          (derivativeOverlapModulus s a M v))
      (derivativeSupport (affineDerivNumerator (a j) (M j) v) (M j) /
        gcd (derivativeSupport (affineDerivNumerator (a j) (M j) v) (M j))
          (derivativeOverlapModulus s a M v)) := by
    apply isCoprime_residual_moduli (squarefree_derivativeSupport _ _)
    exact @Finset.dvd_lcm F[X] (ι × ι) _ polynomialNormalizedGCDMonoid s
      (fun ij : ι × ι =>
        gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) v) (M ij.1))
          (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) v) (M ij.2)))
      (i,j) (hs i j hij)
  exact (hold.of_isCoprime_of_dvd_left
    (noncoprimeOverlapResidualSupport_dvd s B a M hB hsB v i)).of_isCoprime_of_dvd_right
      (noncoprimeOverlapResidualSupport_dvd s B a M hB hsB v j)

/-- The combined new residual degree is no larger than the old combined degree,
so adding fixed common factors does not worsen the sharp short-interval degree condition. -/
theorem natDegree_prod_noncoprimeOverlapResidualSupport_le (s : Finset (ι × ι))
    (B a M : ι → F[X]) (hB : ∀ i, (B i).Monic) (hsB : ∀ i, Squarefree (B i))
    (v : F[X]) :
    (∏ i, noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i) /
      gcd (noncoprimeDerivativeSupport (B i) (affineDerivNumerator (a i) (M i) v) (M i))
        (noncoprimeOverlapModulus s B a M v)).natDegree ≤
      (∏ i, derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i) /
        gcd (derivativeSupport (affineDerivNumerator (a i) (M i) v) (M i))
          (derivativeOverlapModulus s a M v)).natDegree := by
  apply natDegree_le_of_dvd
    (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => noncoprimeOverlapResidualSupport_dvd s B a M hB hsB v i))
  exact (monic_prod_of_monic _ _ (fun i _ => monic_div_gcd (monic_derivativeSupport _ _))).ne_zero

end ChowlaAndTwinPrimeOverFqT
