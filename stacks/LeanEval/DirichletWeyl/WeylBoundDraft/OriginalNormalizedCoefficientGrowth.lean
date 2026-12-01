module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalHeckeNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityCoefficientGrowth
public import Mathlib.NumberTheory.LSeries.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalNormalizedCoefficientGrowth
open EffectiveNebentypus AutomorphicLaplacian OriginalHeckeNormalization
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The genuine normalized twisted coefficients inherit quadratic growth, including the zero-rho1 case. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n →
    ‖coefficient χ u lam he n‖ ≤ C*(n:ℝ)^2 := by
  obtain ⟨C,hC,hb⟩ := OriginalInfinityCoefficientGrowth.exists_bound χ u lam he
  let r := ‖OriginalHeckeCoefficients.coefficient χ u lam he 1‖⁻¹
  have hr : 0≤r := inv_nonneg.mpr (norm_nonneg _)
  refine ⟨C*(r+1),by positivity,fun n hn => ?_⟩
  have hc : ‖χ (n:ZMod q)‖ ≤ 1 := χ.norm_le_one _
  have hB : ‖OriginalHeckeCoefficients.coefficient χ u lam he (n:ℤ)‖ ≤ C*(n:ℝ)^2 := by
    simpa only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)] using hb (n:ℤ)
  rw [coefficient_eq,norm_div,norm_mul,div_eq_mul_inv]
  calc
    _ ≤ (1*(C*(n:ℝ)^2))*r := mul_le_mul_of_nonneg_right
      (mul_le_mul hc hB (norm_nonneg _) (by positivity)) hr
    _ ≤ C*(r+1)*(n:ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]

/-- Absolute convergence of the actual normalized Dirichlet series in an explicit right half-plane. -/
theorem summable {s : ℂ} (hs : 3<s.re) : LSeriesSummable (coefficient χ u lam he) s := by
  obtain ⟨C,hC,hb⟩ := exists_bound χ u lam he
  apply LSeriesSummable_of_le_const_mul_rpow (x := 3) hs
  refine ⟨C,fun n hn => ?_⟩
  simpa only [show (3:ℝ)-1=2 by norm_num,Real.rpow_two] using hb n (Nat.pos_of_ne_zero hn)

end DirichletWeylBound.OriginalNormalizedCoefficientGrowth
