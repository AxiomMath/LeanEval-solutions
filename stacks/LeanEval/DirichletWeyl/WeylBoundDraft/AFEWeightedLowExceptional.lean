module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedLowSeedExponential
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEComplexExceptionalWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalKLExceptional

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AFEWeightedLowExceptional
open Complex MeasureTheory Set
open scoped ComplexConjugate

variable {q : ℕ} (T : ℝ) (hT : 0<T) (χ : DirichletCharacter ℂ q)
    (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

def synthesis : ℝ→ℂ := KLCompactIsometry.synthesis (AFEWeightedLowPacket.packet T χ j x)

include hT hj hx
lemma continuous : ContinuousOn (synthesis T χ j x) (Ioi 0) := by
  have h := KLWholelineInversion.continuous_positive (AFEWeightedLowPacket.packet T χ j x)
    (AFEWeightedLowPacket.continuous T χ j hj hx) (AFEWeightedLowSchwartz.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ j hj x hx)
  exact continuousOn_iff_continuous_domRestrict.mpr h

lemma real_inversion (t : ℝ) : KLComplexForward.value (synthesis T χ j x) (t:ℂ)=
    AFEWeightedLowSchwartz.complexPacket T χ j x (t:ℂ) := by
  rw [AFEWeightedLowSchwartz.complexPacket_real]
  change KLHilbertCompactAPI.forwardIntegral (synthesis T χ j x) t=_
  unfold synthesis
  rw [KLWholelineInversion.inversion_abs _ (AFEWeightedLowPacket.continuous T χ j hj hx)
    (AFEWeightedLowPacket.even T χ j x) (AFEWeightedLowSchwartz.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.weighted_eq T hT χ j hj x hx)]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,AFEWeightedLowPacket.even]

/-- The spatial moment is proved from the actual wide-strip contour and the three spectral zeros. -/
lemma spatial_moment : IntegrableOn (fun u : ℝ => ‖synthesis T χ j x u‖/u^2) (Ioi 0) := by
  have hi := AFEWeightedLowSeedExponential.integrable_moment T hT χ j hj x hx
  have hc : 0<2*Real.pi := by positivity
  have hscale : IntegrableOn (fun u : ℝ =>
      ‖synthesis T χ j x ((2*Real.pi)*u)‖/((2*Real.pi)*u)^2) (Ioi 0) := by
    apply (integrable_comp_exp (fun u : ℝ =>
      ‖synthesis T χ j x ((2*Real.pi)*u)‖/((2*Real.pi)*u)^2)).mp
    apply (hi.const_mul ((2*Real.pi)^2)⁻¹).congr
    filter_upwards [] with r
    rw [AFEWeightedLowSeedExponential.profile_eq_synthesis,Real.exp_neg,smul_eq_mul]
    unfold synthesis
    field_simp
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => ‖synthesis T χ j x u‖/u^2) 0 hc).mp hscale
  simpa only [mul_zero] using h

/-- Actual holomorphic exceptional continuation of the weighted original KL synthesis. -/
theorem inversion {z : ℂ} (hz : |z.im|<1) :
    KLComplexForward.value (synthesis T χ j x) z=AFEWeightedLowSchwartz.complexPacket T χ j x z := by
  apply KLComplexForward.eqOn_of_real (continuous T hT χ j hj x hx)
    (spatial_moment T hT χ j hj x hx) _ (real_inversion T hT χ j hj x hx) hz
  intro w hw
  have hwide : |w.im|<3/2 := by change |w.im|<1 at hw;linarith
  exact (LowTestSquareRootPacket.analyticAt T hwide).mul
    (GL2ExtendedHolomorphy.analytic_weight χ j hj hx w hwide)

/-- The literal Hermitian original transform recovers the genuine exceptional AFE factor. -/
theorem transform {ν : ℝ} (hν : |ν|<1) :
    OriginalPoincareBessel.transform (ν:ℂ) 1 (OriginalKLAFEWeightedLow.seed T χ j x)=
      LowTestSquareRootPacket.packet T (I*(ν:ℂ))*ExceptionalAFEWeight.weight χ j ν x := by
  change OriginalPoincareBessel.transform (ν:ℂ) 1 (PoincareKLSeed.seed (2*Real.pi) (synthesis T χ j x))=_
  rw [OriginalKLExceptional.transform_real_order,inversion T hT χ j hj x hx (by simpa using hν),
    AFEWeightedLowSchwartz.complexPacket,AFEComplexExceptionalWeight.weight]

lemma integrable_transform {ν : ℝ} (hν : |ν|<1) :
    IntegrableOn (fun y : ℝ => OriginalKLAFEWeightedLow.seed T χ j x y/(y:ℂ)^2*
      conj (OriginalPoincareBessel.profile (ν:ℂ) 1 y)) (Ioi 0) := by
  have h := OriginalKLExceptional.integrable_transform (continuous T hT χ j hj x hx)
    (spatial_moment T hT χ j hj x hx) (z:=-I*(ν:ℂ)) (by simpa using hν)
  have he : I*(-I*(ν:ℂ))=(ν:ℂ) := by simp [←mul_assoc]
  simpa only [he,OriginalKLAFEWeightedLow.seed,OriginalKLSynthesisSeed.seed,synthesis] using h

end DirichletWeylBound.AFEWeightedLowExceptional
