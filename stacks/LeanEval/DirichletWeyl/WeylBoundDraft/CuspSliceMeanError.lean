module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspPoincareMeanError
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspSliceDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspHorizontalPoincare

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspSliceMeanError
open MeasureTheory CuspHorizontalPoincare CuspTailEnergy CuspNebentypus RationalCuspAtlas
open KloostermanCosets CongruenceSubgroup
variable {q : ℕ} [NeZero q]

/-- The actual mean error is present exactly at singular cusps. -/
def meanError (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (i : Orbits q) (y : ℝ) : ℝ := by
  classical
  exact if Singular χ (matrix i) then
    ‖∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F (matrix i) y x‖ ^ 2 else 0

 theorem meanError_nonneg (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (i : Orbits q) (y : ℝ) : 0 ≤ meanError χ F i y := by
  classical
  unfold meanError
  split_ifs <;> positivity

/-- Genuine mode-sensitive slice Poincaré with a mean error for arbitrary smooth approximants. -/
theorem density_bound (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ)
    (hF : ∀ g : Gamma0 q, ∀ z, F (g • z) = nebentypus χ g * F z)
    (i : Orbits q) {y : ℝ} (hy : 0 < y)
    (hs : ContDiff ℝ 1 (slice (q := q) F (matrix i) y)) :
    massDensity (q := q) F (matrix i) y ≤
      (2 * atlasConstant χ) * energyDensity (q := q) F (matrix i) y + 2 * meanError χ F i y := by
  classical
  by_cases hi : Singular χ (matrix i)
  · have hp := CuspPoincareMeanError.mean_error hs
    have hc : 4 ≤ atlasConstant χ := by
      simpa only [constant, ite_eq_left hi] using constant_le_atlas χ i
    have he := energyDensity_nonneg (q := q) F (matrix i) y
    have hm : (∫ x in Set.Ico (0:ℝ) 1, slice (q := q) F (matrix i) y x) =
        ∫ x in (0:ℝ)..1, slice (q := q) F (matrix i) y x := by
      rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    simp only [meanError, ite_eq_left hi, hm, massDensity, energyDensity]
    change massDensity (q := q) F (matrix i) y ≤
      (2 * atlasConstant χ) * energyDensity (q := q) F (matrix i) y +
        2 * ‖∫ x in (0:ℝ)..1, slice (q := q) F (matrix i) y x‖ ^ 2
    change massDensity (q := q) F (matrix i) y ≤
      8 * energyDensity (q := q) F (matrix i) y + _ at hp
    nlinarith
  · have hp := horizontal χ F hF (matrix i) y hy
      (by simpa [slice_eq_line F (matrix i) y hy] using hs) (fun h => (hi h).elim)
    rw [← slice_eq_line F (matrix i) y hy] at hp
    change massDensity (q := q) F (matrix i) y ≤ constant χ (matrix i) * energyDensity (q := q) F (matrix i) y at hp
    have he := energyDensity_nonneg (q := q) F (matrix i) y
    have hc := constant_le_atlas χ i
    have hA := atlasConstant_nonneg χ
    simp only [meanError, ite_eq_right hi, mul_zero, add_zero]
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) he)

end DirichletWeylBound.CuspSliceMeanError
