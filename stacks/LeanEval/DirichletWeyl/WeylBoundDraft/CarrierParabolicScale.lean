module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicScale
open Real

/-- A central radius that contains both the Fresnel and spectral stationary scales. -/
def radius (T X : ℝ) : ℝ := (T+Real.sqrt X)/X

lemma positive {T X : ℝ}(hT : 0<T)(hX : 0<X) : 0<radius T X := by
  unfold radius
  positivity

lemma stationary_le {T X : ℝ}(hX : 0<X) : T/X≤radius T X := by
  unfold radius
  gcongr
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

lemma quadratic_lower {T X : ℝ}(hT : 0≤T)(hX : 0<X) : 1≤X*(radius T X)^2 := by
  have hs := Real.sq_sqrt hX.le
  unfold radius
  rw [div_pow]
  have he : X*((T+Real.sqrt X)^2/X^2)=(T+Real.sqrt X)^2/X := by field_simp
  rw [he,le_div_iff₀ hX]
  nlinarith [Real.sqrt_nonneg X]

lemma quadratic {T X : ℝ}(hX : 0<X) : X*(radius T X)^2≤2*(1+T^2/X) := by
  have hs := Real.sq_sqrt hX.le
  have hn : 0≤(T-Real.sqrt X)^2 := sq_nonneg _
  unfold radius
  rw [div_pow]
  have he : X*((T+Real.sqrt X)^2/X^2)=(T+Real.sqrt X)^2/X := by field_simp
  rw [he,div_le_iff₀ hX]
  have he' : 2*(1+T^2/X)*X=2*(X+T^2) := by field_simp
  rw [he']
  nlinarith

lemma length {T X : ℝ}(hT : 0<T)(hX : 0<X) : radius T X≤2*(1+T^2/X)/T := by
  have hs := Real.sq_sqrt hX.le
  have hn := sq_nonneg (T-Real.sqrt X)
  apply (le_div_iff₀ hT).mpr
  unfold radius
  rw [div_mul_eq_mul_div,div_le_iff₀ hX]
  have he : 2*(1+T^2/X)*X=2*(X+T^2) := by field_simp
  rw [he]
  nlinarith [sq_nonneg T]

lemma smallU_length {T X : ℝ}(hT : 0<T)(hX : 0<X)(hU : T^2/X≤1) : radius T X≤4/T := by
  exact (length hT hX).trans (by gcongr;linarith)

lemma transition_quadratic {T X Q θ : ℝ}(hX : 0<X)(hQ : 1≤Q)(hθ : 0≤θ)
    (hU : T^2/X≤Q^θ) : X*(radius T X)^2≤4*Q^θ := by
  have hpow : 1≤Q^θ := Real.one_le_rpow hQ hθ
  exact (quadratic (T:=T) hX).trans (by linarith)

lemma transition_length {T X Q θ : ℝ}(hT : 0<T)(hX : 0<X)(hQ : 1≤Q)(hθ : 0≤θ)
    (hU : T^2/X≤Q^θ) : radius T X≤4*Q^θ/T := by
  have hpow : 1≤Q^θ := Real.one_le_rpow hQ hθ
  exact (length hT hX).trans (div_le_div_of_nonneg_right (by linarith) hT.le)

end DirichletWeylBound.CarrierParabolicScale
