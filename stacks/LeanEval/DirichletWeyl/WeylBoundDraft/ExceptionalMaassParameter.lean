module
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassStrictSpectralOrder

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ExceptionalMaassParameter
open ComplexOrder

/-- The genuine real order of an exceptional Maass eigenvalue. -/
def parameter (lam : ℝ) : ℝ := Real.sqrt (1/4-lam)

lemma parameter_nonneg (lam : ℝ) : 0≤parameter lam := Real.sqrt_nonneg _

lemma parameter_sq {lam : ℝ} (hlam : lam≤1/4) : (parameter lam)^2=1/4-lam :=
  Real.sq_sqrt (sub_nonneg.mpr hlam)

lemma parameter_lt_half {lam : ℝ} (hL : 0<lam) (hlam : lam≤1/4) : parameter lam<1/2 :=
  (MaassStrictSpectralOrder.exceptional hL hlam).2

lemma abs_parameter_lt_half {lam : ℝ} (hL : 0<lam) (hlam : lam≤1/4) : |parameter lam|<1/2 := by
  rw [abs_of_nonneg (parameter_nonneg _)]
  exact parameter_lt_half hL hlam

/-- The actual canonical complex square-root order equals the real exceptional order. -/
theorem canonical_order {lam : ℝ} (hlam : lam≤1/4) :
    Complex.sqrt (1/4-(lam:ℂ))=(parameter lam:ℂ) := by
  have hnon : (0:ℂ)≤((1/4-lam:ℝ):ℂ) := by exact_mod_cast sub_nonneg.mpr hlam
  rw [show (1/4-(lam:ℂ))=((1/4-lam:ℝ):ℂ) from by push_cast; ring,
    Complex.sqrt_of_nonneg hnon]
  rfl

end DirichletWeylBound.ExceptionalMaassParameter
