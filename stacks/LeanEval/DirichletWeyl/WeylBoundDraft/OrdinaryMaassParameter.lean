module
public import Mathlib.Analysis.RCLike.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.OrdinaryMaassParameter
open ComplexOrder

/-- The ordinary real spectral parameter; its use requires lambda at least one quarter. -/
def parameter (lam : ℝ) : ℝ := Real.sqrt (lam-1/4)

lemma parameter_nonneg (lam : ℝ) : 0≤parameter lam := Real.sqrt_nonneg _

lemma parameter_sq {lam : ℝ} (hlam : 1/4≤lam) : (parameter lam)^2=lam-1/4 :=
  Real.sq_sqrt (sub_nonneg.mpr hlam)

lemma eigenvalue_eq {lam : ℝ} (hlam : 1/4≤lam) : lam=1/4+(parameter lam)^2 := by
  rw [parameter_sq hlam]
  ring

/-- The canonical complex order in the actual Fourier classification equals I times the real parameter. -/
theorem canonical_order {lam : ℝ} (hlam : 1/4≤lam) :
    Complex.sqrt (1/4-(lam:ℂ))=Complex.I*(parameter lam:ℂ) := by
  have hnon : (0:ℂ)≤((lam-1/4:ℝ):ℂ) := by exact_mod_cast sub_nonneg.mpr hlam
  rw [show (1/4-(lam:ℂ))= -((lam-1/4:ℝ):ℂ) from by push_cast; ring,
    Complex.sqrt_neg_of_nonneg hnon,Complex.sqrt_of_nonneg hnon]
  rfl

end DirichletWeylBound.OrdinaryMaassParameter
