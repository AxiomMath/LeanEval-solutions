module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhRepresentation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHyperbolic
open Complex MeasureTheory Set Filter

lemma plus_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ x : ℝ) :
    AdmissibleShortTransform.transform χ false T Δ y₁ y₂ x=
      AdmissibleShortCoshRepresentation.transform χ T Δ y₁ y₂ x := by
  simp only [AdmissibleShortTransform.transform,Bool.false_eq_true,ite_false,AdmissibleShortCoshRepresentation.transform]
  congr 1

lemma minus_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ x : ℝ) :
    AdmissibleShortTransform.transform χ true T Δ y₁ y₂ x=
      AdmissibleShortSinhSpectral.transform χ T Δ y₁ y₂ x := rfl

lemma amplitude_even {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(v : ℝ) :
    AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ (-v)=AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v := by
  rw [AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂,
    AdmissibleShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂,AdmissibleShortCoshAmplitude.jet_neg]
  simp only [pow_zero,one_mul]

lemma integrable_cosh {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(x : ℝ) :
    Integrable (fun v : ℝ => (Real.cos (x*Real.cosh v):ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v) := by
  apply (AdmissibleShortSinhRepresentation.integrable_amplitude χ hΔ hDT hy₁ hy₂).norm.mono'
  · exact ((by fun_prop : Continuous (fun v : ℝ => (Real.cos (x*Real.cosh v):ℂ))).mul
      (AdmissibleShortCoshAmplitude.contDiff_amplitude χ hΔ hDT hy₁ hy₂).continuous).aestronglyMeasurable
  · filter_upwards [] with v
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- The genuine corrected PLUS transform, with its literal full-real normalization. -/
theorem plus_full {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(hx : 0<x) :
    AdmissibleShortTransform.transform χ false T Δ y₁ y₂ x=(2/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*
      ∫v : ℝ,(Real.cos (x*Real.cosh v):ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v := by
  let f : ℝ→ℂ := fun v => (Real.cos (x*Real.cosh v):ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v
  have he : ∀v,f (-v)=f v := by intro v;simp only [f,Real.cosh_neg,amplitude_even χ hΔ hDT hy₁ hy₂]
  have h := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at h
  rw [show (fun v => f (-v))=f from funext he] at h
  have hi := integrable_cosh χ hΔ hDT hy₁ hy₂ x
  have ha := intervalIntegral.integral_Iic_add_Ioi (b:=0) hi.integrableOn hi.integrableOn
  change (∫v in Iic (0:ℝ),f v)+(∫v in Ioi (0:ℝ),f v)=∫v : ℝ,f v at ha
  rw [←h] at ha
  rw [plus_eq,AdmissibleShortCoshRepresentation.transform_eq_cosh χ hΔ hDT hy₁ hy₂ hx]
  change (4/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*(∫v in Ioi (0:ℝ),f v)=_
  rw [←ha]
  ring

/-- The genuine corrected MINUS transform, retaining the full sinh resonance. -/
theorem minus_full {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(hx : 0<x) :
    AdmissibleShortTransform.transform χ true T Δ y₁ y₂ x=(1/(Real.pi:ℂ))*(Δ:ℂ)*(T:ℂ)*
      ∫v : ℝ,(Real.cos (x*Real.sinh v):ℂ)*AdmissibleShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v := by
  rw [minus_eq]
  exact AdmissibleShortSinhRepresentation.transform_eq_sinh χ hΔ hDT hy₁ hy₂ hx

end DirichletWeylBound.AdmissibleShortHyperbolic
