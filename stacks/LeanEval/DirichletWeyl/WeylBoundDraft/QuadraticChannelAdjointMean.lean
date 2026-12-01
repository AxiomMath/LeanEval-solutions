module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticChannelLogTests
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelAdjointMean
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Covering.Besicovitch

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticChannelAdjointMean
open Complex MeasureTheory Set CompactQuotientL2 NonquadraticLogarithmicChannel
open QuadraticChannelAdjoint NormalizedIncompleteLaplacian PositiveComplexL2Tests
open HorizontalMeanPairing CuspidalZeroMode CuspScaling
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 = 1)

/-- The actual physical positive-height L² adjoint, obtained by the inverse logarithmic unitary. -/
def physicalAdjoint : DomainL2 q →L[ℂ] H :=
  LogarithmicL2Unitary.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (restriction χ)

open OriginalChannelAdjointMean (originalMean inner_profile_integral locallyIntegrable_height_conj)

include hχ in
lemma inner_profile (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) (φ : PositiveTestSpace.space) :
    inner ℂ (physicalAdjoint χ F) (toLp (profile φ)) =
      ∫ y : ℝ, φ.val y • originalMean χ F y := by
  have hi := QuadraticChannelLogTests.inner_logTest χ hχ F hF φ
  rw [OriginalIncompleteEisenstein.inner_eq_mean χ F 1 (InfinityIncompleteSeries.singular_one χ)] at hi
  refine Eq.trans ?_ hi
  rw [OriginalLogFourierTests.logTest_toLp]
  change inner ℂ (LogarithmicL2Unitary.equiv.symm (restriction χ F)) (toLp (profile φ)) = _
  simpa only [LinearIsometryEquiv.apply_symm_apply, restriction] using
    (LogarithmicL2Unitary.equiv.inner_map_map
      (LogarithmicL2Unitary.equiv.symm (restriction χ F)) (toLp (profile φ))).symm

include hχ in
/-- Weak identification follows from actual incomplete-series pairings and the fundamental lemma. -/
theorem height_conj_ae (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    (fun y : ℝ => (y:ℂ) * conj (physicalAdjoint χ F y)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      originalMean χ F := by
  have ha := locallyIntegrable_height_conj (physicalAdjoint χ F)
  have hm := OriginalMeanLocal.locallyIntegrableOn χ F 1
  have hz : ∀ᵐ y ∂volume, y ∈ Ioi (0:ℝ) →
      ((y:ℂ) * conj (physicalAdjoint χ F y) - originalMean χ F y) = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (ha.sub hm)
    intro φ hφ hc hs
    let ψ : PositiveTestSpace.space := ⟨φ, ⟨hφ,hc,hs⟩⟩
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (PositiveTestSpace.integrable_pair ha ψ.property)
      (PositiveTestSpace.integrable_pair hm ψ.property)]
    exact sub_eq_zero.mpr ((inner_profile_integral (physicalAdjoint χ F) ψ).symm.trans
      (inner_profile χ hχ F hF ψ))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hz] with y hy
  exact sub_eq_zero.mp hy

include hχ in
/-- Exact representative formula. The stored mean already conjugates the original quotient vector. -/
theorem physicalAdjoint_ae (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    (physicalAdjoint χ F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun y => conj (originalMean χ F y) / (y:ℂ) := by
  filter_upwards [height_conj_ae χ hχ F hF, ae_restrict_mem measurableSet_Ioi] with y he hy
  have hc := congrArg conj he
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))).mpr (by
    simpa only [mul_comm] using hc)

include hχ in
/-- Global physical L² integrability is a consequence of the bounded adjoint, with no premise on means. -/
theorem memLp_mean_div (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    MemLp (fun y => conj (originalMean χ F y) / (y:ℂ)) 2 (volume.restrict (Ioi (0:ℝ))) :=
  MemLp.ae_eq (physicalAdjoint_ae χ hχ F hF) (Lp.memLp (physicalAdjoint χ F))

include hχ in
/-- Literal logarithmic representative of the original channel adjoint. -/
theorem restriction_ae (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    (restriction χ F : ℝ → ℂ) =ᵐ[volume]
      LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ)) := by
  have h := (LogarithmicL2Unitary.equiv_ae (physicalAdjoint χ F)).trans
    (LogarithmicL2Functions.ae_lift (physicalAdjoint_ae χ hχ F hF))
  simpa only [physicalAdjoint, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply] using h

include hχ in
/-- The actual lifted horizontal-mean profile is globally L² on the logarithmic axis. -/
theorem memLp_lift_mean (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    MemLp (LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ))) 2 volume :=
  LogarithmicL2Functions.memLp_lift (memLp_mean_div χ hχ F hF)

/-- Exact Fourier transform of the literal original horizontal-mean profile in L². -/
theorem channelTransform_eq (F : DomainL2 q) (hF : inner ℂ (QuadraticConstantVector.oneVector q) F = 0) :
    channelTransform χ F = ScalarFourierResolvent.transform
      ((memLp_lift_mean χ hχ F hF).toLp
        (LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ)))) := by
  change ScalarFourierResolvent.transform (restriction χ F) = _
  congr 1
  apply Lp.ext
  exact (restriction_ae χ hχ F hF).trans (memLp_lift_mean χ hχ F hF).coeFn_toLp.symm

end DirichletWeylBound.QuadraticChannelAdjointMean
