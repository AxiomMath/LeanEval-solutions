module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScaling
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.RationalCuspAtlas
public import LeanEval.DirichletWeyl.WeylBoundDraft.KloostermanCosets
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspTailEnergy
open CuspHorizontalPoincare CuspScaling CuspNebentypus RationalCuspAtlas KloostermanCosets
open CongruenceSubgroup MeasureTheory
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Actual cusp slice; the default ofComplex extension is immaterial at positive height. -/
def slice (F : UpperHalfPlane → ℂ) (σ : SL2) (y x : ℝ) : ℂ :=
  F (scaling q σ • UpperHalfPlane.ofComplex ⟨x,y⟩)

theorem slice_eq_line (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) (hy : 0 < y) :
    slice (q := q) F σ y = line (q := q) F σ y hy := by
  funext x
  simp only [slice,line,UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,point]

def massDensity (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ‖slice (q := q) F σ y x‖^2

def energyDensity (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ‖deriv (slice (q := q) F σ y) x‖^2

theorem massDensity_nonneg (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) :
    0 ≤ massDensity (q := q) F σ y :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)

theorem energyDensity_nonneg (F : UpperHalfPlane → ℂ) (σ : SL2) (y : ℝ) :
    0 ≤ energyDensity (q := q) F σ y :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => sq_nonneg _)

/-- Original normalized hyperbolic cusp mass in horizontal and vertical coordinates. -/
def tailMass (F : UpperHalfPlane → ℂ) (σ : SL2) (Y : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Set.Ioi Y, ENNReal.ofReal (massDensity (q := q) F σ y / y^2)

/-- Actual horizontal derivative energy in the normalized Euclidean cusp coordinates. -/
def tailEnergy (F : UpperHalfPlane → ℂ) (σ : SL2) (Y : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Set.Ioi Y, ENNReal.ofReal (energyDensity (q := q) F σ y)

theorem density_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : ZeroMode χ F) (i : Orbits q) {Y y : ℝ} (hY : 0 < Y) (hy : Y < y)
    (hs : ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    massDensity (q := q) F (matrix i) y / y^2 ≤
      (atlasConstant χ / Y^2) * energyDensity (q := q) F (matrix i) y := by
  have hyp := hY.trans hy
  have hp := horizontal_atlas χ F hF hm i y hyp (by simpa [slice_eq_line F (matrix i) y hyp] using hs)
  rw [← slice_eq_line F (matrix i) y hyp] at hp
  change massDensity F (matrix i) y ≤ atlasConstant χ * energyDensity F (matrix i) y at hp
  have hyy : Y^2 ≤ y^2 := by nlinarith
  calc
    massDensity F (matrix i) y / y^2 ≤
        (atlasConstant χ * energyDensity F (matrix i) y) / y^2 :=
      div_le_div_of_nonneg_right hp (sq_nonneg y)
    _ ≤ (atlasConstant χ * energyDensity F (matrix i) y) / Y^2 :=
      div_le_div_of_nonneg_left (mul_nonneg (atlasConstant_nonneg χ) (energyDensity_nonneg F (matrix i) y))
        (sq_pos_of_pos hY) hyy
    _ = _ := by ring

/-- The Y^-2 cusp estimate, valid as an extended nonnegative-integral inequality. -/
theorem tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : ZeroMode χ F) {Y : ℝ} (hY : 0 < Y) (i : Orbits q)
    (hs : ∀ y > Y, ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    tailMass (q := q) F (matrix i) Y ≤
      ENNReal.ofReal (atlasConstant χ / Y^2) * tailEnergy (q := q) F (matrix i) Y := by
  unfold tailMass tailEnergy
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [← ENNReal.ofReal_mul (div_nonneg (atlasConstant_nonneg χ) (sq_nonneg Y))]
  exact ENNReal.ofReal_le_ofReal (density_bound χ F hF hm i hY hy (hs y hy))

/-- All actual rational cusps share one constant, independent of function and truncation height. -/
theorem total_tail_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (hm : ZeroMode χ F) {Y : ℝ} (hY : 0 < Y)
    (hs : ∀ i : Orbits q, ∀ y > Y, ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    (∑ i : Orbits q, tailMass (q := q) F (matrix i) Y) ≤
      ENNReal.ofReal (atlasConstant χ / Y^2) * ∑ i : Orbits q, tailEnergy (q := q) F (matrix i) Y := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => tail_bound χ F hF hm hY i (hs i))

end DirichletWeylBound.CuspTailEnergy
