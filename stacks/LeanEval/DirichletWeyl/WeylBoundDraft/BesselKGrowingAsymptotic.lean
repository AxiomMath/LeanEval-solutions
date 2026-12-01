module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKGrowingCompanion
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPrimitive

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BesselKGrowingCompanion
open Complex Filter BesselKSpatialJets
open scoped Topology

def leadingConstant (a : ℝ) : ℝ := Real.sqrt (Real.pi/2)/Real.sqrt a

lemma leadingConstant_pos {a : ℝ} (ha : 0 < a) : 0 < leadingConstant a := by
  dsimp [leadingConstant]
  positivity

lemma tendsto_scaled_inverse_square (ν : ℂ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ => (Real.exp (-(2*a*y)) : ℂ)*(radial ν a y^2)⁻¹)
      atTop (𝓝 (((leadingConstant a : ℝ) : ℂ)^2)⁻¹) := by
  have hn : (leadingConstant a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leadingConstant_pos ha).ne'
  have h := ((BesselKLargeAsymptotic.tendsto_exp_mul_radial ν ha).pow 2).inv₀ (pow_ne_zero 2 hn)
  apply h.congr
  intro y
  have he : Real.exp (-(2*a*y)) = (Real.exp (a*y)^2)⁻¹ := by
    rw [Real.exp_neg,pow_two,← Real.exp_add]
    congr 2
    ring
  simp only [he,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,mul_inv_rev]
  ring

/-- The genuine reduction-of-order companion has the positive growing exponential asymptotic. -/
theorem tendsto_scaled_growing (ν : ℂ) {a Y : ℝ} (ha : 0 < a) (hY : 0 < Y)
    (hn : ∀ u : ℝ, Y ≤ u → radial ν a u ≠ 0) :
    Tendsto (fun y : ℝ => (Real.exp (-(a*y)) : ℂ)*growing ν a Y y)
      atTop (𝓝 (1/(2*(a : ℂ)*(leadingConstant a : ℂ)))) := by
  have hc := ReductionOrderCompanion.continuousOn_inverse_sq
    (fun u hu => hasDerivAt_radial ν ha (hY.trans_le hu)) hn
  have hp := ExponentialPrimitive.tendsto_integral (show 0 < 2*a by positivity) hc
    (by simpa only [mul_assoc] using tendsto_scaled_inverse_square ν ha)
  have hf := BesselKLargeAsymptotic.tendsto_exp_mul_radial ν ha
  have h := hf.mul hp
  have hc0 : (leadingConstant a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (leadingConstant_pos ha).ne'
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have he : ((leadingConstant a : ℂ))*(((leadingConstant a : ℂ)^2)⁻¹/(2*a : ℝ)) =
      1/(2*(a : ℂ)*(leadingConstant a : ℂ)) := by
    push_cast
    field_simp
  change Tendsto _ atTop (𝓝 (((leadingConstant a : ℂ))*(((leadingConstant a : ℂ)^2)⁻¹/((2*a : ℝ) : ℂ)))) at h
  rw [he] at h
  apply h.congr
  intro y
  have he : (Real.exp (a*y) : ℂ)*(Real.exp (-((2*a)*y)) : ℂ) = (Real.exp (-(a*y)) : ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add]
    congr 2
    ring
  dsimp [growing,ReductionOrderCompanion.companion,ReductionOrderCompanion.primitive]
  calc
    _ = ((Real.exp (a*y) : ℂ)*(Real.exp (-((2*a)*y)) : ℂ))*
        (radial ν a y*(∫u in Y..y,(radial ν a u^2)⁻¹)) := by ring
    _ = _ := by rw [he]

end DirichletWeylBound.BesselKGrowingCompanion
