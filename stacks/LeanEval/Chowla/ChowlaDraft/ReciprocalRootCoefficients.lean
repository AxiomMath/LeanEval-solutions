module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Coefficient bounds from root bounds

Bounds the coefficients of power series of the form `∏ (1 - a_i T)^{-1}` and converts bounds on Dirichlet-series roots into coefficient bounds (`norm_coeff_of_dirichlet_root_bound`).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section

/-- The geometric series is the inverse of a linear factor, with no convergence condition. -/
theorem powerSeries_geometric_inverse (a : ℂ) :
    PowerSeries.mk (fun n => a^n) =
      (1-PowerSeries.C a*PowerSeries.X : PowerSeries ℂ)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simpa only [map_mul,map_sub,map_one,PowerSeries.rescale_X,PowerSeries.rescale_mk,
    Pi.one_apply,mul_one] using h

/-- Coefficient bound for a finite product of geometric series. -/
theorem norm_coeff_geometric_product_le {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {R : ℝ} (_hR : 0≤ R) (ha : ∀ i∈s, ‖a i‖≤ R) (n : ℕ) :
    ‖PowerSeries.coeff n (∏ i∈s, PowerSeries.mk (fun j => a i^j))‖ ≤
      ((s.card+n-1).choose n : ℝ)*R^n := by
  rw [PowerSeries.coeff_prod]
  calc
    _ ≤ ∑ l∈s.finsuppAntidiag n, ‖∏ i∈s, PowerSeries.coeff (l i)
        (PowerSeries.mk (fun j => a i^j))‖ := norm_sum_le _ _
    _ ≤ ∑ l∈s.finsuppAntidiag n, R^n := by
      apply Finset.sum_le_sum
      intro l hl
      simp only [PowerSeries.coeff_mk,norm_prod,norm_pow]
      calc
        _ ≤ ∏ i∈s, R^(l i) := Finset.prod_le_prod₀ (by intros; positivity)
          (by intro i hi; exact pow_le_pow_left₀ (norm_nonneg _) (ha i hi) _)
        _ = R^n := by rw [Finset.prod_pow_eq_pow_sum,(Finset.mem_finsuppAntidiag.mp hl).1]
    _ = _ := by simp [Finset.card_finsuppAntidiag_nat_eq_choose]

/-- Reciprocal roots of norm at most R give the standard binomial coefficient bound. -/
theorem norm_coeff_inverse_linear_product_le {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    {R : ℝ} (hR : 0≤ R) (ha : ∀ i∈s, ‖a i‖≤ R) (n : ℕ) :
    ‖PowerSeries.coeff n (∏ i∈s,
      (1-PowerSeries.C (a i)*PowerSeries.X : PowerSeries ℂ)⁻¹)‖ ≤
      ((s.card+n-1).choose n : ℝ)*R^n := by
  simpa only [powerSeries_geometric_inverse] using norm_coeff_geometric_product_le s a hR ha n

/-- Inversion commutes with finite products of formal power series over a field. -/
theorem powerSeries_inverse_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ) :
    (∏ i∈s, f i)⁻¹ = ∏ i∈s, (f i)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha,PowerSeries.mul_inv_rev,ih,mul_comm]

/-- A finite linear-factorization of an invertible series controls the coefficients
of its convolution inverse. This theorem makes no analytic assertion about the roots. -/
theorem norm_coeff_of_inverse_factorization {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (L M : PowerSeries ℂ) (hL : L=∏ i∈s, (1-PowerSeries.C (a i)*PowerSeries.X))
    (hML : M*L=1) {R : ℝ} (hR : 0≤ R) (ha : ∀ i∈s, ‖a i‖≤ R) (n : ℕ) :
    ‖PowerSeries.coeff n M‖ ≤ ((s.card+n-1).choose n : ℝ)*R^n := by
  have h0 : PowerSeries.constantCoeff L≠0 := by rw [hL]; simp
  have hM := (PowerSeries.eq_inv_iff_mul_eq_one h0).mpr hML
  rw [hM,hL,powerSeries_inverse_prod]
  exact norm_coeff_inverse_linear_product_le s a hR ha n

/-- The precise binomial exponent required by polynomial Dirichlet–Möbius RH. -/
theorem norm_coeff_of_dirichlet_root_bound {r c : ℕ} (hr : r< c)
    (a : Fin r → ℂ) (L M : PowerSeries ℂ)
    (hL : L=∏ i, (1-PowerSeries.C (a i)*PowerSeries.X)) (hML : M*L=1)
    {q : ℝ} (hq : 0≤ q) (ha : ∀ i, ‖a i‖≤ q^((1 : ℝ)/2)) (n : ℕ) :
    ‖PowerSeries.coeff n M‖ ≤ q^((n : ℝ)/2)*((n+c-2).choose n : ℝ) := by
  have h := norm_coeff_of_inverse_factorization Finset.univ a L M hL hML
    (Real.rpow_nonneg hq _) (fun i _ => ha i) n
  have hchoose : (r+n-1).choose n ≤ (n+c-2).choose n :=
    Nat.choose_le_choose n (by omega)
  have hpow : (q^((1 : ℝ)/2))^n=q^((n : ℝ)/2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hq]
    congr 1
    ring
  simp only [Finset.card_univ,Fintype.card_fin,hpow] at h
  exact h.trans (by
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hq _)
    exact_mod_cast hchoose)

end
end ChowlaAndTwinPrimeOverFqT
