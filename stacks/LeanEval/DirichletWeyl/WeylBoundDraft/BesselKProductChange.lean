module
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Linear

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.BesselKProductChange
open MeasureTheory Set

/-- The genuine sum/difference change on the hyperbolic integration plane. -/
def change : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma change_apply (p : ℝ × ℝ) : change p=(p.1+p.2,p.1-p.2) := rfl

lemma injective : Function.Injective change := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [change_apply] at h₁ h₂
  ext <;> linarith

lemma range_change : range change=univ := by
  apply Set.eq_univ_of_forall
  intro p
  refine ⟨((p.1+p.2)/2,(p.1-p.2)/2),?_⟩
  ext <;> simp only [change_apply] <;> ring

lemma square_change : change.toLinearMap.comp change.toLinearMap=
    (2:ℝ) • (LinearMap.id : (ℝ×ℝ) →ₗ[ℝ] (ℝ×ℝ)) := by
  ext <;> simp [change_apply] <;> ring

lemma abs_det : |change.det|=2 := by
  have h := congrArg LinearMap.det square_change
  simp only [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,Module.finrank_prod,
    Module.finrank_self,mul_one] at h
  have hs := sq_abs change.det
  have hn := abs_nonneg change.det
  change change.det*change.det=(2:ℝ)^(1+1) at h
  norm_num at h
  nlinarith

/-- Absolute integrability transfer under the actual invertible linear change. -/
lemma integrable_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (ℝ×ℝ) → F) : Integrable g ↔ Integrable (fun p => g (change p)) := by
  let : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (volume.prod volume).IsAddHaarMeasure
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure (ℝ×ℝ)) MeasurableSet.univ
    (fun p (_ : p∈(univ : Set (ℝ×ℝ))) => change.hasFDerivAt.hasFDerivWithinAt)
    injective.injOn g
  simpa only [image_univ,range_change,integrableOn_univ,abs_det,
    integrable_fun_smul_iff (by norm_num : (2:ℝ)≠0)] using h

/-- The exact factor two in the two-dimensional change of variables. -/
lemma integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : (ℝ×ℝ) → F) : (∫p,g p)=(2:ℝ) • ∫p,g (change p) := by
  let : (volume : Measure (ℝ×ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (volume.prod volume).IsAddHaarMeasure
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ×ℝ)) MeasurableSet.univ
    (fun p (_ : p∈(univ : Set (ℝ×ℝ))) => change.hasFDerivAt.hasFDerivWithinAt)
    injective.injOn g
  simpa only [image_univ,range_change,setIntegral_univ,abs_det,integral_smul] using h

end DirichletWeylBound.BesselKProductChange
