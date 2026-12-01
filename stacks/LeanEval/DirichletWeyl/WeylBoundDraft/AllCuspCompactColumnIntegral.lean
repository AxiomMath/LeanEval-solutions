module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnCompactIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspExtendedColumn
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnFunctionalEquation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactColumnIntegral
open Classical Complex MeasureTheory AllCuspLogPackets
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_extended (hχ : χ^2≠1) (j : SingularCusp χ)
    (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ=>a.val t*AllCuspExtendedColumn.column χ j z
      (AllCuspColumnFunctionalEquation.point t)) := by
  have hc : Continuous (fun t : ℝ=>AllCuspExtendedColumn.column χ j z
      (AllCuspColumnFunctionalEquation.point t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (AllCuspExtendedColumn.analyticAt_column χ hχ j z
      (AllCuspColumnFunctionalEquation.point_re t).ge).continuousAt.comp (by
        unfold AllCuspColumnFunctionalEquation.point
        fun_prop)
  exact ((CompactSmoothL2Tests.smooth a).continuous.mul hc).integrable_of_hasCompactSupport
    (CompactSmoothL2Tests.compact a).mul_right

lemma extended_ae (j : SingularCusp χ) (z : UpperHalfPlane) :
    (fun t : ℝ=>AllCuspExtendedColumn.column χ j z (AllCuspColumnFunctionalEquation.point t))=ᵐ[volume]
      fun t=>AllCuspNormalizedContinuation.column χ j z (AllCuspColumnFunctionalEquation.point t) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  exact AllCuspExtendedColumn.column_eq χ j z (AllCuspColumnFunctionalEquation.point_ne_half ht)

lemma integrable_original (hχ : χ^2≠1) (j : SingularCusp χ)
    (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ=>a.val t*AllCuspNormalizedContinuation.column χ j z
      (AllCuspColumnFunctionalEquation.point t)) := by
  exact (integrable_extended χ hχ j a z).congr ((Filter.EventuallyEq.refl _ _).mul (extended_ae χ j z))

lemma extended_integral_eq (j : SingularCusp χ) (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    (∫t : ℝ,a.val t*AllCuspExtendedColumn.column χ j z (AllCuspColumnFunctionalEquation.point t))=
      AllCuspColumnCompactIntegral.value χ j a z := by
  apply integral_congr_ae
  exact (Filter.EventuallyEq.refl _ _).mul (extended_ae χ j z)

end DirichletWeylBound.AllCuspCompactColumnIntegral
