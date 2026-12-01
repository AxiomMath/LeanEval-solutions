module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialRadical

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Deterministic overlap algebra for affine derivative numerators. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators Classical ChowlaAndTwinPrimeOverFqT

variable {F : Type*} [Field F]

/-- Numerator of the derivative of the rational function `a/M`. -/
noncomputable def rationalDerivNumerator (a M : F[X]) : F[X] :=
  a.derivative * M - a * M.derivative

/-- The affine derivative numerator on a fixed derivative fiber. -/
noncomputable def affineDerivNumerator (a M v : F[X]) : F[X] :=
  M ^ 2 * v + rationalDerivNumerator a M

/-- Cross numerator which eliminates the derivative fiber parameter. -/
noncomputable def derivativeCrossNumerator (ai Mi aj Mj : F[X]) : F[X] :=
  Mj ^ 2 * rationalDerivNumerator ai Mi - Mi ^ 2 * rationalDerivNumerator aj Mj

/-- Elimination of the common derivative parameter. -/
theorem derivativeCrossNumerator_eq (ai Mi aj Mj v : F[X]) :
    derivativeCrossNumerator ai Mi aj Mj =
      Mj ^ 2 * affineDerivNumerator ai Mi v -
        Mi ^ 2 * affineDerivNumerator aj Mj v := by
  unfold derivativeCrossNumerator affineDerivNumerator
  ring

/-- Every common divisor of two derivative numerators divides their cross numerator. -/
theorem gcd_dvd_derivativeCrossNumerator {ai Mi aj Mj v Ei Ej : F[X]}
    (hi : Ei ∣ affineDerivNumerator ai Mi v)
    (hj : Ej ∣ affineDerivNumerator aj Mj v) :
    gcd Ei Ej ∣ derivativeCrossNumerator ai Mi aj Mj := by
  rw [derivativeCrossNumerator_eq ai Mi aj Mj v]
  exact dvd_sub (dvd_mul_of_dvd_right ((gcd_dvd_left Ei Ej).trans hi) _)
    (dvd_mul_of_dvd_right ((gcd_dvd_right Ei Ej).trans hj) _)

/-- A coprime linear congruence determines at most one residue class of its argument. -/
theorem dvd_sub_of_linear_congruences {G C B v w : F[X]}
    (hcop : IsCoprime G C) (hv : G ∣ C * v + B) (hw : G ∣ C * w + B) :
    G ∣ v - w := by
  apply hcop.dvd_of_dvd_mul_left
  convert dvd_sub hv hw using 1
  ring

/-- Simultaneous coprime linear congruences determine at most one residue class modulo
 the lcm of their moduli. -/
theorem finset_lcm_dvd_sub_of_linear_congruences {ι : Type*} (s : Finset ι)
    (G C B : ι → F[X]) {v w : F[X]}
    (hcop : ∀ i ∈ s, IsCoprime (G i) (C i))
    (hv : ∀ i ∈ s, G i ∣ C i * v + B i)
    (hw : ∀ i ∈ s, G i ∣ C i * w + B i) :
    s.lcm G ∣ v - w := by
  apply Finset.lcm_dvd
  intro i hi
  exact dvd_sub_of_linear_congruences (hcop i hi) (hv i hi) (hw i hi)

/-- The squarefree modulus outside `M` that can support the derivative character. -/
noncomputable def derivativeSupport (D M : F[X]) : F[X] :=
  polynomialRadical D / gcd (polynomialRadical D) M

/-- The derivative support divides its original numerator. -/
theorem derivativeSupport_dvd (D M : F[X]) : derivativeSupport D M ∣ D :=
  (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left (polynomialRadical D) M)).trans
    (polynomialRadical_dvd D)

/-- The derivative support is monic. -/
theorem monic_derivativeSupport (D M : F[X]) : (derivativeSupport D M).Monic :=
  monic_div_gcd (monic_polynomialRadical D)

/-- The derivative support is squarefree. -/
theorem squarefree_derivativeSupport (D M : F[X]) : Squarefree (derivativeSupport D M) :=
  squarefree_div_gcd (squarefree_polynomialRadical D)

/-- The derivative support is coprime to the multiplier modulus. -/
theorem isCoprime_derivativeSupport (D M : F[X]) : IsCoprime (derivativeSupport D M) M :=
  isCoprime_polynomialRadical_div_gcd D M

/-- The gcd of two derivative supports divides the fixed cross numerator. -/
theorem derivativeSupport_gcd_dvd_cross (ai Mi aj Mj v : F[X]) :
    gcd (derivativeSupport (affineDerivNumerator ai Mi v) Mi)
      (derivativeSupport (affineDerivNumerator aj Mj v) Mj) ∣
        derivativeCrossNumerator ai Mi aj Mj :=
  gcd_dvd_derivativeCrossNumerator (derivativeSupport_dvd _ _)
    (derivativeSupport_dvd _ _)

/-- An overlap modulus is coprime to either original affine modulus. -/
theorem isCoprime_gcd_derivativeSupport_right (Di Mi Dj Mj : F[X]) :
    IsCoprime (gcd (derivativeSupport Di Mi) (derivativeSupport Dj Mj)) Mj :=
  (isCoprime_derivativeSupport Dj Mj).of_isCoprime_of_dvd_left
    (gcd_dvd_right (derivativeSupport Di Mi) (derivativeSupport Dj Mj))

/-- A finite lcm of squarefree polynomials is squarefree. -/
theorem squarefree_finset_lcm {ι : Type*} (s : Finset ι) (G : ι → F[X])
    (hs : ∀ i ∈ s, Squarefree (G i)) : Squarefree (s.lcm G) := by
  have hn : s.lcm G ≠ 0 := Finset.lcm_ne_zero_iff.mpr
    (fun i hi => (hs i hi).ne_zero)
  apply IsRadical.squarefree hn
  intro n f hf
  apply Finset.lcm_dvd
  intro i hi
  exact (hs i hi).isRadical n f ((Finset.dvd_lcm hi).trans hf)

/-- A nonzero polynomial lcm is canonically monic. -/
theorem monic_finset_lcm {ι : Type*} (s : Finset ι) (G : ι → F[X])
    (hs : ∀ i ∈ s, G i ≠ 0) : (s.lcm G).Monic := by
  have h := Polynomial.monic_normalize (Finset.lcm_ne_zero_iff.mpr hs)
  rwa [Finset.normalize_lcm] at h

/-- Combined overlap modulus for an arbitrary finite set of index pairs. -/
noncomputable def derivativeOverlapModulus {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v : F[X]) : F[X] :=
  s.lcm fun ij => gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) v) (M ij.1))
    (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) v) (M ij.2))

/-- The combined overlap modulus is squarefree. -/
theorem squarefree_derivativeOverlapModulus {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v : F[X]) : Squarefree (derivativeOverlapModulus s a M v) := by
  apply squarefree_finset_lcm
  intro ij hij
  exact (squarefree_derivativeSupport _ _).gcd_left _

/-- The combined overlap modulus is monic. -/
theorem monic_derivativeOverlapModulus {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v : F[X]) : (derivativeOverlapModulus s a M v).Monic := by
  apply monic_finset_lcm
  intro ij hij
  exact ((squarefree_derivativeSupport _ _).gcd_left _).ne_zero

/-- The combined overlap modulus divides a fixed product, independently of the derivative. -/
theorem derivativeOverlapModulus_dvd_prod_cross {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v : F[X]) :
    derivativeOverlapModulus s a M v ∣
      ∏ ij ∈ s, derivativeCrossNumerator (a ij.1) (M ij.1) (a ij.2) (M ij.2) := by
  apply Finset.lcm_dvd
  intro ij hij
  exact (derivativeSupport_gcd_dvd_cross _ _ _ _ _).trans (Finset.dvd_prod_of_mem _ hij)

/-- A realized tuple of overlap gcds forces a unique derivative residue modulo its lcm. -/
theorem derivativeOverlapModulus_dvd_sub_of_gcd_eq {ι : Type*} (s : Finset (ι × ι))
    (a M : ι → F[X]) (v w : F[X])
    (heq : ∀ ij ∈ s,
      gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) v) (M ij.1))
          (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) v) (M ij.2)) =
      gcd (derivativeSupport (affineDerivNumerator (a ij.1) (M ij.1) w) (M ij.1))
          (derivativeSupport (affineDerivNumerator (a ij.2) (M ij.2) w) (M ij.2))) :
    derivativeOverlapModulus s a M v ∣ v - w := by
  apply Finset.lcm_dvd
  intro ij hij
  apply dvd_sub_of_linear_congruences
    ((isCoprime_gcd_derivativeSupport_right _ _ _ _).pow_right (n := 2))
  · exact (gcd_dvd_right _ _).trans (derivativeSupport_dvd _ _)
  · rw [heq ij hij]
    exact (gcd_dvd_right _ _).trans (derivativeSupport_dvd _ _)

/-- Once every pairwise gcd is removed, the residual squarefree moduli are coprime. -/
theorem isCoprime_residual_moduli {Ei Ej U : F[X]} (hi : Squarefree Ei)
    (hij : gcd Ei Ej ∣ U) : IsCoprime (Ei / gcd Ei U) (Ej / gcd Ej U) := by
  have hicop := isCoprime_div_gcd_of_squarefree hi.ne_zero hi (M := U)
  apply IsRelPrime.isCoprime
  intro d hdi hdj
  apply hicop.isUnit_of_dvd' hdi
  apply dvd_trans (dvd_gcd ?_ ?_) hij
  · exact hdi.trans (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left Ei U))
  · exact hdj.trans (EuclideanDomain.div_dvd_of_dvd (gcd_dvd_left Ej U))

end ChowlaAndTwinPrimeOverFqT
