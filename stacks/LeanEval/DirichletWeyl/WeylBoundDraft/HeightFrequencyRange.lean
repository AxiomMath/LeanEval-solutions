module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NonoscillatoryRange
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.HeightFrequencyRange
open Real

/-- The natural small-X Fourier cutoff keeps its full height dependence. -/
theorem natural_frequency_le {Q T X η κ : ℝ} (hQ : 1≤Q) (hT : 1≤T)
    (hη : 0≤η) (hX : X≤T^2*Q^η) :
    8*(T+X)*Q^κ≤16*T^2*Q^(η+κ) := by
  have hT2 : T≤T^2 := by nlinarith
  have hp : 1≤Q^η := Real.one_le_rpow hQ hη
  have ht : T≤T^2*Q^η := hT2.trans (le_mul_of_one_le_right (sq_nonneg _) hp)
  calc
    _ ≤ 8*(T^2*Q^η+T^2*Q^η)*Q^κ := by gcongr
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hQ)];ring

/-- Three genuine frequencies at most16T²Q^eta have this product bound. -/
theorem product_frequency_le {Q T η : ℝ} (hQ : 0<Q) {μ : Fin 3 → ℝ}
    (hμ0 : ∀ i,0≤μ i) (hμ : ∀ i, μ i≤16*T^2*Q^η) :
    (∏ i, μ i)≤4096*T^6*Q^(3*η) := by
  calc
    _ ≤ ∏ _i : Fin 3,16*T^2*Q^η :=
      Finset.prod_le_prod₀ (fun i _ => hμ0 i) (fun i _ => hμ i)
    _ = _ := by
      simp only [Fin.prod_univ_three]
      rw [show Q^(3*η)=Q^η*Q^η*Q^η by rw [← Real.rpow_add hQ,← Real.rpow_add hQ];congr 1;ring]
      ring

/-- The derivative height remains a fixed quadratic power of T. -/
theorem height_le {Q T X η : ℝ} (hQ : 1≤Q) (hT : 1≤T) (hη : 0≤η)
    (hX : X≤T^2*Q^η) {μ : Fin 3 → ℝ} (hμ : ∀ i, |μ i|≤16*T^2*Q^η) :
    1+T+X+(∑ i, |μ i|)≤54*T^2*Q^η := by
  have hp : 1≤Q^η := Real.one_le_rpow hQ hη
  have ht2 : T≤T^2 := by nlinarith
  have ht : T≤T^2*Q^η := ht2.trans (le_mul_of_one_le_right (sq_nonneg _) hp)
  have hs : ∑ i : Fin 3, |μ i|≤48*T^2*Q^η := by
    calc
      _ ≤ ∑ _i : Fin 3, 16*T^2*Q^η := Finset.sum_le_sum (fun i _ => hμ i)
      _ = _ := by simp;ring
  linarith

/-- Polynomial bounds for the actual physical scales suffice for the small epsilon factors. -/
theorem scale_product_le {Q C L : ℝ} (hQ : 2≤Q) (hC : 0<C) (hL : 0≤L)
    (hCQ : C≤Q^L) {M : Fin 3 → ℝ} (hM0 : ∀ i,0≤M i) (hM : ∀ i,M i≤Q^L) :
    (C*(∏ i,M i))*(1+(∏ i,M i)/C)≤Q^(6*L+1) := by
  have hQ1 : 1≤Q := by linarith
  have hQ0 : 0<Q := by linarith
  have hMprod := NonoscillatoryRange.product_frequency_le hQ0 hM0 hM
  have hprod0 : 0≤∏ i,M i := Finset.prod_nonneg (fun i _ => hM0 i)
  calc
    _ = C*(∏ i,M i)+(∏ i,M i)^2 := by field_simp
    _ ≤ Q^L*Q^(3*L)+(Q^(3*L))^2 := by gcongr
    _ = Q^(4*L)+Q^(6*L) := by
      rw [← Real.rpow_add hQ0,← Real.rpow_mul_natCast hQ0.le]
      congr 2 <;> push_cast <;> ring
    _ ≤ 2*Q^(6*L) := by
      have := Real.rpow_le_rpow_of_exponent_le hQ1 (show 4*L≤6*L by linarith)
      linarith
    _ ≤ Q*Q^(6*L) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by nth_rw 1 [← Real.rpow_one Q];rw [← Real.rpow_add hQ0];congr 1;ring

end DirichletWeylBound.HeightFrequencyRange
