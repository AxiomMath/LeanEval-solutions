module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.NonoscillatoryParameters
open Real

/-- The conductor powers cancel exactly on the common half-plus-epsilon line. -/
theorem conductor_cancellation {Q S : ℝ} (hQ : 0 < Q) (hS : 0 ≤ S) (ε : ℝ) :
    (S/Q)^(1/2+ε)*Q^(3/2+ε)/Q = S^(1/2+ε) := by
  have hpow : Q^(3/2+ε) = Q^(1/2+ε)*Q := by
    rw [show (3/2 : ℝ)+ε=(1/2+ε)+1 by ring,Real.rpow_add hQ,Real.rpow_one]
  rw [Real.div_rpow hS hQ.le,hpow]
  field_simp

/-- Product of the three scaled spatial frequencies equals X squared times P. -/
theorem frequency_product (C : ℝ) (N M : Fin 3 → ℝ) :
    (∏ i, (N i*M i/C)) = (∏ i, N i)*(∏ i, M i)/C^3 := by
  simp only [Fin.prod_univ_three]
  field_simp

/-- The nonoscillatory square-root factor is controlled by the frequency product,
without a loss from either small or large P. -/
theorem square_root_factor_le {X P D : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hprod : X^2*P ≤ D) : X^2*Real.sqrt P*Real.sqrt (1+P) ≤ X*Real.sqrt D+D := by
  have hP2 := Real.sq_sqrt hP
  have hD2 := Real.sq_sqrt hD
  have hsum : Real.sqrt (1+P) ≤ 1+Real.sqrt P := by
    have he := Real.sq_sqrt (by positivity : 0 ≤ 1+P)
    nlinarith [Real.sqrt_nonneg P,Real.sqrt_nonneg (1+P)]
  have hfirst : X*Real.sqrt P ≤ Real.sqrt D := by
    have hnon : 0 ≤ X*Real.sqrt P := mul_nonneg hX (Real.sqrt_nonneg _)
    have hs : (X*Real.sqrt P)^2 ≤ (Real.sqrt D)^2 := by rw [mul_pow,hP2,hD2]; exact hprod
    nlinarith [Real.sqrt_nonneg D]
  calc
    _ ≤ X^2*Real.sqrt P*(1+Real.sqrt P) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = X*(X*Real.sqrt P)+X^2*(Real.sqrt P)^2 := by ring
    _ = X*(X*Real.sqrt P)+X^2*P := by rw [hP2]
    _ ≤ X*Real.sqrt D+D := add_le_add (mul_le_mul_of_nonneg_left hfirst hX) hprod

/-- A polynomial low-height bound, with the complete small/large spectral factor retained. -/
theorem low_height_factor_le {X P T D : ℝ} (hX : 0 ≤ X) (hP : 0 ≤ P)
    (hT : 1 ≤ T) (hD : 1 ≤ D) (hprod : X^2*P ≤ D) (hupper : X ≤ T^2*D) :
    X^2*Real.sqrt P*Real.sqrt (1+P) ≤ 2*T^2*D^2 := by
  have hs := square_root_factor_le hX hP (by linarith) hprod
  have hsd : Real.sqrt D ≤ D := by
    have he := Real.sq_sqrt (show 0 ≤ D by linarith)
    nlinarith [Real.sqrt_nonneg D]
  have hT2 : 1 ≤ T^2 := by nlinarith
  have hsmall : D ≤ T^2*D^2 := by
    calc
      D ≤ D^2 := by nlinarith
      _ ≤ T^2*D^2 := le_mul_of_one_le_left (sq_nonneg D) hT2
  calc
    _ ≤ X*Real.sqrt D+D := hs
    _ ≤ (T^2*D)*D+D := by gcongr
    _ ≤ 2*T^2*D^2 := by nlinarith

/-- The authorized interior contour loss is explicit in the actual block coefficient;
this lemma never assumes uniformity as delta tends to zero. -/
theorem interior_block_le {X P T D H : ℝ} (hX : 0 < X) (hP : 0 ≤ P)
    (hT : 1 ≤ T) (hD : 1 ≤ D) (hH : 0 ≤ H) (hprod : X^2*P ≤ D)
    (hupper : X ≤ T^2*D) (δ : ℝ) (N : ℕ) :
    T*X^(2-2*δ)*Real.sqrt P*Real.sqrt (1+P)*H^N ≤
      2*T^3*D^2*X^(-2*δ)*H^N := by
  have h := low_height_factor_le hX.le hP hT hD hprod hupper
  have he : X^(2-2*δ) = X^2*X^(-2*δ) := by
    rw [show (2:ℝ)-2*δ=2+(-2*δ) by ring,Real.rpow_add hX,Real.rpow_two]
  rw [he]
  calc
    _ = (T*X^(-2*δ)*H^N)*(X^2*Real.sqrt P*Real.sqrt (1+P)) := by ring
    _ ≤ (T*X^(-2*δ)*H^N)*(2*T^2*D^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end DirichletWeylBound.NonoscillatoryParameters
