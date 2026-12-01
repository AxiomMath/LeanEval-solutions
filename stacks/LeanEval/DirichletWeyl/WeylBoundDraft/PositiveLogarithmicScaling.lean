module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TestedMacdonaldProduct

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PositiveLogarithmicScaling
open Complex MeasureTheory Set MacdonaldProductCoordinates KLHilbertMeasures PositiveWeightedL2Core
open scoped ComplexConjugate

/-- Positive scaling preserves the exact logarithmic integration measure. -/
lemma integral (F : ℝ → ℂ) {c : ℝ} (hc : 0<c) :
    (∫x : ℝ in Ioi 0,F x/(x:ℂ))=∫y : ℝ in Ioi 0,F (c*y)/(y:ℂ) := by
  have he (y : ℝ) : F (c*y)/(y:ℂ)=(c:ℂ)*(F (c*y)/((c*y:ℝ):ℂ)) := by
    rw [Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  simp_rw [he]
  rw [integral_const_mul,integral_comp_mul_left_Ioi (fun x : ℝ => F x/(x:ℂ)) 0 hc,
    mul_zero,Complex.real_smul,Complex.ofReal_inv]
  rw [←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]

lemma tested_real (f g : core) (d : ℝ) :
    TestedMacdonaldProduct.spatial f g d=
      ∫b : ℝ in Ioi 0,(∫a : ℝ in Ioi 0,
        extend f a*conj (extend g b)*(weight a b d:ℂ)/(a:ℂ))/(b:ℂ) := by
  have he (b : Positive) : (∫a : Positive,f.val a*conj (g.val b)*(weight a b d:ℂ) ∂spatial)=
      ∫a : ℝ in Ioi 0,extend f a*conj (extend g b)*(weight a b d:ℂ)/(a:ℂ) := by
    simp_rw [←extend_apply f,←extend_apply g]
    rw [integral_spatial (fun a : ℝ => extend f a*conj (extend g b)*(weight a b d:ℂ))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    simp only [spatialWeight,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
    ring
  unfold TestedMacdonaldProduct.spatial
  simp_rw [he]
  rw [integral_spatial (fun b : ℝ => ∫a : ℝ in Ioi 0,
    extend f a*conj (extend g b)*(weight a b d:ℂ)/(a:ℂ))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro b hb
  dsimp only
  simp only [spatialWeight,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  ring

/-- Both physical heights may be scaled simultaneously without changing dx/x dy/y. -/
lemma tested_scaled (f g : core) (d : ℝ) {c : ℝ} (hc : 0<c) :
    TestedMacdonaldProduct.spatial f g d=
      ∫z : ℝ in Ioi 0,(∫y : ℝ in Ioi 0,
        extend f (c*y)*conj (extend g (c*z))*(weight (c*y) (c*z) d:ℂ)/(y:ℂ))/(z:ℂ) := by
  rw [tested_real,integral (fun b : ℝ => ∫a : ℝ in Ioi 0,
    extend f a*conj (extend g b)*(weight a b d:ℂ)/(a:ℂ)) hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  dsimp only
  rw [integral (fun a : ℝ => extend f a*conj (extend g (c*z))*(weight a (c*z) d:ℂ)) hc]

end DirichletWeylBound.PositiveLogarithmicScaling
