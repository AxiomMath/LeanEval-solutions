module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFricke

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalReflectionFricke
open UpperHalfPlane Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma actions_commute (z : UpperHalfPlane) :
    J • (FrickeMatrix.W q • z) = FrickeMatrix.W q • (J • z) := by
  apply UpperHalfPlane.ext
  simp only [coe_J_smul, FrickeMatrix.coe_smul, map_div₀, map_neg, map_one,
    map_mul, map_natCast]
  ring

/-- The true geometric reflection commutes with Fricke, with the target inverse character explicit. -/
lemma operator_commute (F : DomainL2 q) :
    OriginalReflection.operator (χ⁻¹) (OriginalFricke.operator χ F) =
      OriginalFricke.operator χ (OriginalReflection.operator χ F) := by
  have hW := (measurePreserving_smul J volume).quasiMeasurePreserving.ae_eq_comp
    (OriginalFricke.operator_representative χ F)
  have hR := (measurePreserving_smul (FrickeMatrix.W q) volume).quasiMeasurePreserving.ae_eq_comp
    (OriginalReflection.operator_representative χ F)
  apply Lp.ext
  filter_upwards [OriginalReflection.value_ae (χ⁻¹) (OriginalFricke.operator χ F),
    OriginalFricke.value_ae χ (OriginalReflection.operator χ F),
    hW.filter_mono (ae_mono Measure.restrict_le_self),
    hR.filter_mono (ae_mono Measure.restrict_le_self)] with z hl hr hw hr'
  change (OriginalReflection.value (χ⁻¹) (OriginalFricke.operator χ F)) z =
    (OriginalFricke.value χ (OriginalReflection.operator χ F)) z
  rw [hl, hr]
  exact hw.trans ((congrArg (representative χ F) (actions_commute (q := q) z).symm).trans hr'.symm)

end DirichletWeylBound.OriginalReflectionFricke
