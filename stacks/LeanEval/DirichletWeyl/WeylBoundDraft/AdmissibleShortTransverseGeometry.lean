module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseGeometry
abbrev Space := ProductMellin.Space 4

/-- Literal normalized logarithmic H coordinates: the modulus changes X reciprocally,
while each stationary frequency changes with its own positive coordinate. -/
def coordinates (u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (p : Space × ℝ) :
    AdmissibleShortFullLogGaussianPhysical.Space :=
  WithLp.toLp 2 ![u+p.1 3,p.2,a 0*Real.exp (-p.1 0),a 1*Real.exp (-p.1 1),
    a 2*Real.exp (-p.1 2),r₁,r₂]

lemma contDiff_coordinates (u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (coordinates u r₁ r₂ a) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> dsimp [coordinates] <;> fun_prop

lemma coordinates_eq {X : ℝ} (hX : 0<X) (Y₁ Y₂ v : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    coordinates (Real.log X) (Real.log Y₁) (Real.log Y₂) a (z,v)=
      AdmissibleShortFullLogGaussianPhysical.point (X/(ProductMellin.expPoint z 3)) v
        (fun i => a i*ProductMellin.expPoint z i.castSucc) Y₁ Y₂ := by
  ext i
  fin_cases i
  · change Real.log X+z 3=Real.log (X/Real.exp (-z 3))
    rw [Real.log_div hX.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  all_goals rfl

/-- The actual physical Gaussian value at the normalized H coordinates. -/
lemma physical_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ v : ℝ) {X : ℝ} (hX : 0<X) (a : Fin 3 → ℝ) (z : Space) :
    AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b
      (coordinates (Real.log X) (Real.log Y₁) (Real.log Y₂) a (z,v))=
      AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂
        (X/(ProductMellin.expPoint z 3)) (fun i => a i*ProductMellin.expPoint z i.castSucc) v := by
  rw [coordinates_eq hX,AdmissibleShortFullLogGaussianPhysical.physical_point]
  exact div_pos hX (Real.exp_pos _)

/-- Exact residual cubic-ratio scale in the same normalized logarithmic coordinates. -/
lemma residual_scale (X : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    (X/(ProductMellin.expPoint z 3))*
      ((a 0*ProductMellin.expPoint z 0)*(a 1*ProductMellin.expPoint z 1)*(a 2*ProductMellin.expPoint z 2))=
    (X*(a 0*a 1*a 2))*CubicPhaseMellin.ratio (ProductMellin.expPoint z) := by
  unfold CubicPhaseMellin.ratio
  ring

end DirichletWeylBound.AdmissibleShortTransverseGeometry
