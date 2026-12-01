module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ReciprocalRootCoefficients

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact formal logarithmic derivatives and finite root power sums. -/
namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section

/-- Multiplication by X makes formal differentiation multiply the nth coefficient by n. -/
theorem powerSeries_coeff_X_derivative (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) f) =
      (n : ℂ)*PowerSeries.coeff n f := by
  cases n with
  | zero => rw [mul_comm,PowerSeries.coeff_zero_mul_X]; simp
  | succ n =>
    rw [mul_comm,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_derivative]
    simp only [Nat.cast_add,Nat.cast_one,mul_comm]

/-- Formal logarithmic derivatives are additive on products of invertible series. -/
theorem powerSeries_X_logDerivative_mul (f g : PowerSeries ℂ)
    (hf : PowerSeries.constantCoeff f ≠ 0) (hg : PowerSeries.constantCoeff g ≠ 0) :
    PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (f*g)*(f*g)⁻¹ =
      PowerSeries.X*(PowerSeries.derivative (R := ℂ)) f*f⁻¹ +
        PowerSeries.X*(PowerSeries.derivative (R := ℂ)) g*g⁻¹ := by
  rw [Derivation.leibniz,PowerSeries.mul_inv_rev]
  simp only [smul_eq_mul]
  calc
    _ = (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) f*f⁻¹)*(g*g⁻¹) +
        (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) g*g⁻¹)*(f*f⁻¹) := by ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel f hf,PowerSeries.mul_inv_cancel g hg,mul_one,mul_one]

/-- Formal logarithmic derivatives are additive on finite products of invertible series. -/
theorem powerSeries_X_logDerivative_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) ≠ 0) :
    PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (∏ i ∈ s, f i)*(∏ i ∈ s, f i)⁻¹ =
      ∑ i ∈ s, PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (f i)*(f i)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,
      powerSeries_X_logDerivative_mul _ _ (hf a (by simp))
        (by simpa only [map_prod] using Finset.prod_ne_zero_iff.mpr (fun i hi => hf i (by simp [hi]))),
      ih (fun i hi => hf i (by simp [hi]))]

/-- The logarithmic derivative of one normalized factor has coefficients minus its powers. -/
theorem powerSeries_coeff_X_logDerivative_linear (a : ℂ) (n : ℕ) (hn : 0< n) :
    PowerSeries.coeff n (PowerSeries.X*
      (PowerSeries.derivative (R := ℂ)) (1-PowerSeries.C a*PowerSeries.X)*
        (1-PowerSeries.C a*PowerSeries.X)⁻¹) = -a^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hd : (PowerSeries.derivative (R := ℂ)) (1-PowerSeries.C a*PowerSeries.X) = -PowerSeries.C a := by
    simp [map_sub,Derivation.leibniz]
  rw [hd,←powerSeries_geometric_inverse]
  have he : PowerSeries.X * -PowerSeries.C a * PowerSeries.mk (fun j => a^j) =
      -(PowerSeries.C a*PowerSeries.mk (fun j => a^j))*PowerSeries.X := by ring
  rw [he,PowerSeries.coeff_succ_mul_X,map_neg,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
  rw [pow_succ,mul_comm]

/-- A finite normalized factorization gives the exact power sums, with multiplicities. -/
theorem powerSeries_coeff_X_logDerivative_of_factorization {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (L : PowerSeries ℂ)
    (hL : L = ∏ i ∈ s, (1-PowerSeries.C (a i)*PowerSeries.X))
    (n : ℕ) (hn : 0< n) :
    PowerSeries.coeff n (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) L*L⁻¹) =
      -∑ i ∈ s, a i^n := by
  rw [hL,powerSeries_X_logDerivative_prod s _ (by intros; simp),map_sum]
  simp_rw [powerSeries_coeff_X_logDerivative_linear _ n hn]
  simp only [Finset.sum_neg_distrib]

end
end ChowlaAndTwinPrimeOverFqT
