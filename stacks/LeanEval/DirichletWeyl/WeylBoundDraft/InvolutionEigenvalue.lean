module
import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Torsion.Field

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.InvolutionEigenvalue

/-- A nonzero eigenvector of a linear involution has eigenvalue one or minus one. -/
theorem eq_one_or_neg_one {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (T : E →ₗ[𝕜] E) (hT : Function.Involutive T) {v : E} (hv : v ≠ 0)
    {a : 𝕜} (ha : T v = a • v) : a = 1 ∨ a = -1 := by
  have he : (a*a) • v = (1:𝕜) • v := by
    rw [mul_smul,← ha,← map_smul,← ha,hT,one_smul]
  have hsq : a*a=1 := (smul_left_injective 𝕜 hv) he
  exact mul_self_eq_one_iff.mp hsq

end DirichletWeylBound.InvolutionEigenvalue
