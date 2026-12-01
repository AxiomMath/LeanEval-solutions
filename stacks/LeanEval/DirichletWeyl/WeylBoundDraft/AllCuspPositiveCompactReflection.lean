module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCriticalColumnRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactReflectionIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveCompactReflection
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspColumnFunctionalEquation
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_original (j : SingularCusp χ) (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ=>a.val t*AllCuspNormalizedContinuation.column χ j z (point t)) := by
  have hc : Continuous (fun t : ℝ=>AllCuspExtendedColumn.column χ j z (point t)) := by
    have hp (t : ℝ) : point t=(1/2:ℂ)+(t:ℂ)*I := by unfold point;ring
    simp_rw [hp]
    exact AllCuspCriticalColumnRegularity.continuous χ j z
  have H := ((CompactSmoothL2Tests.smooth a).continuous.mul hc).integrable_of_hasCompactSupport
    (μ:=volume) (CompactSmoothL2Tests.compact a).mul_right
  exact H.congr ((Filter.EventuallyEq.refl _ _).mul (AllCuspCompactColumnIntegral.extended_ae χ j z))

lemma integrable_negative (j : SingularCusp χ) (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ=>a.val t*AllCuspNormalizedContinuation.column χ j z (point (-t))) := by
  have H := (integrable_original χ j (CompactFrequencyReflection.reflect a) z).comp_neg
  simpa only [CompactFrequencyReflection.reflect,neg_neg] using H

/-- Actual reflected compact-column integrals, including compact support meeting the threshold, obey the full original finite scattering equation. -/
lemma sum_scattered (g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace) (z : UpperHalfPlane) :
    (∑j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ j
      (CompactFrequencyReflection.reflect (g j).val) z)=
      ∑i : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ i
        (AllCuspScatteredCompact.scattered χ g i).val z := by
  rw [←Finset.mul_sum,←Finset.mul_sum]
  congr 1
  simp only [AllCuspCompactReflectionIntegral.integral_reflect]
  rw [←integral_finsetSum _ (fun j _=>integrable_negative χ j (g j).val z)]
  change _=∑i : SingularCusp χ,∫t : ℝ,(AllCuspScatteredCompact.scattered χ g i).val.val t*
    AllCuspNormalizedContinuation.column χ i z (point t)
  rw [←integral_finsetSum _ (fun i _=>integrable_original χ i (AllCuspScatteredCompact.scattered χ g i).val z)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  simp_rw [column_functional_equation χ _ z (neg_ne_zero.mpr ht),neg_neg,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [AllCuspScatteredCompact.scattered_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _=>by ring)

end DirichletWeylBound.AllCuspPositiveCompactReflection
