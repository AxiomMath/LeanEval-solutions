module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalChannelProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalLogFourierTests
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Covering.Besicovitch

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalChannelAdjointMean
open Complex MeasureTheory Set CompactQuotientL2 NonquadraticLogarithmicChannel
open OriginalChannelProjection NormalizedIncompleteLaplacian PositiveComplexL2Tests
open HorizontalMeanPairing CuspidalZeroMode CuspScaling
open scoped ComplexConjugate ContDiff
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)

/-- The actual physical positive-height L² adjoint, obtained by the inverse logarithmic unitary. -/
def physicalAdjoint : DomainL2 q →L[ℂ] H :=
  LogarithmicL2Unitary.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (restriction χ hχ)

/-- The literal original conjugated horizontal mean at the normalized infinity scaling. -/
def originalMean (F : DomainL2 q) (y : ℝ) : ℂ :=
  mean (fun z => representative χ F (scaling q 1 • z)) y

lemma inner_profile (F : DomainL2 q) (φ : PositiveTestSpace.space) :
    inner ℂ (physicalAdjoint χ hχ F) (toLp (profile φ)) =
      ∫ y : ℝ, φ.val y • originalMean χ F y := by
  have hi := IsometricChannelProjection.inner_restriction (channel χ hχ) F
    ((OriginalLogFourierTests.logTest φ).toLp 2 volume)
  rw [OriginalLogFourierTests.channel_logTest,
    OriginalIncompleteEisenstein.inner_eq_mean χ F 1 (InfinityIncompleteSeries.singular_one χ)] at hi
  refine Eq.trans ?_ hi
  rw [OriginalLogFourierTests.logTest_toLp]
  change inner ℂ (LogarithmicL2Unitary.equiv.symm (restriction χ hχ F)) (toLp (profile φ)) = _
  simpa only [LinearIsometryEquiv.apply_symm_apply, restriction] using
    (LogarithmicL2Unitary.equiv.inner_map_map
      (LogarithmicL2Unitary.equiv.symm (restriction χ hχ F)) (toLp (profile φ))).symm

lemma inner_profile_integral (F : H) (φ : PositiveTestSpace.space) :
    inner ℂ F (toLp (profile φ)) = ∫ y : ℝ, φ.val y • ((y:ℂ) * conj (F y)) := by
  rw [L2.inner_def]
  calc
    _ = ∫ y in Ioi (0:ℝ), φ.val y • ((y:ℂ) * conj (F y)) := by
      apply integral_congr_ae
      filter_upwards [toLp_ae (profile φ)] with y hy
      rw [hy, profile_apply, RCLike.inner_apply, Complex.real_smul]
      ring
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hy (φ.property.2.2 hh)),zero_smul])

lemma locallyIntegrable_height_conj (F : H) :
    LocallyIntegrableOn (fun y : ℝ => (y:ℂ) * conj (F y)) (Ioi (0:ℝ)) := by
  have h := Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp
    (PositiveComplexL2Density.locallyIntegrableOn F)
  exact h.continuousOn_mul Complex.continuous_ofReal.continuousOn isOpen_Ioi.isLocallyClosed

/-- Weak identification follows from actual incomplete-series pairings and the fundamental lemma. -/
theorem height_conj_ae (F : DomainL2 q) :
    (fun y : ℝ => (y:ℂ) * conj (physicalAdjoint χ hχ F y)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      originalMean χ F := by
  have ha := locallyIntegrable_height_conj (physicalAdjoint χ hχ F)
  have hm := OriginalMeanLocal.locallyIntegrableOn χ F 1
  have hz : ∀ᵐ y ∂volume, y ∈ Ioi (0:ℝ) →
      ((y:ℂ) * conj (physicalAdjoint χ hχ F y) - originalMean χ F y) = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioi (ha.sub hm)
    intro φ hφ hc hs
    let ψ : PositiveTestSpace.space := ⟨φ, ⟨hφ,hc,hs⟩⟩
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (PositiveTestSpace.integrable_pair ha ψ.property)
      (PositiveTestSpace.integrable_pair hm ψ.property)]
    exact sub_eq_zero.mpr ((inner_profile_integral (physicalAdjoint χ hχ F) ψ).symm.trans
      (inner_profile χ hχ F ψ))
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr hz] with y hy
  exact sub_eq_zero.mp hy

/-- Exact representative formula. The stored mean already conjugates the original quotient vector. -/
theorem physicalAdjoint_ae (F : DomainL2 q) :
    (physicalAdjoint χ hχ F : ℝ → ℂ) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      fun y => conj (originalMean χ F y) / (y:ℂ) := by
  filter_upwards [height_conj_ae χ hχ F, ae_restrict_mem measurableSet_Ioi] with y he hy
  have hc := congrArg conj he
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply] at hc
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))).mpr (by
    simpa only [mul_comm] using hc)

include hχ in
/-- Global physical L² integrability is a consequence of the bounded adjoint, with no premise on means. -/
theorem memLp_mean_div (F : DomainL2 q) :
    MemLp (fun y => conj (originalMean χ F y) / (y:ℂ)) 2 (volume.restrict (Ioi (0:ℝ))) :=
  MemLp.ae_eq (physicalAdjoint_ae χ hχ F) (Lp.memLp (physicalAdjoint χ hχ F))

/-- Literal logarithmic representative of the original channel adjoint. -/
theorem restriction_ae (F : DomainL2 q) :
    (restriction χ hχ F : ℝ → ℂ) =ᵐ[volume]
      LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ)) := by
  have h := (LogarithmicL2Unitary.equiv_ae (physicalAdjoint χ hχ F)).trans
    (LogarithmicL2Functions.ae_lift (physicalAdjoint_ae χ hχ F))
  simpa only [physicalAdjoint, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply] using h

include hχ in
/-- The actual lifted horizontal-mean profile is globally L² on the logarithmic axis. -/
theorem memLp_lift_mean (F : DomainL2 q) :
    MemLp (LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ))) 2 volume :=
  LogarithmicL2Functions.memLp_lift (memLp_mean_div χ hχ F)

/-- Exact Fourier transform of the literal original horizontal-mean profile in L². -/
theorem channelTransform_eq (F : DomainL2 q) :
    channelTransform χ hχ F = ScalarFourierResolvent.transform
      ((memLp_lift_mean χ hχ F).toLp
        (LogarithmicL2Functions.lift (fun y => conj (originalMean χ F y) / (y:ℂ)))) := by
  change ScalarFourierResolvent.transform (restriction χ hχ F) = _
  congr 1
  apply Lp.ext
  exact (restriction_ae χ hχ F).trans (memLp_lift_mean χ hχ F).coeFn_toLp.symm

end DirichletWeylBound.OriginalChannelAdjointMean
