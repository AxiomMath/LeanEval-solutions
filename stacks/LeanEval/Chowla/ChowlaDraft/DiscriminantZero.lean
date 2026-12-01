module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DiscriminantSign

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The vanishing criterion for the discriminant of a monic polynomial. -/

namespace Polynomial

variable {F : Type*} [Field F] {f : F[X]}

/-- Monicity removes the leading-coefficient factor introduced by increasing the
right degree bound of the resultant. This also covers the constant polynomial `1`. -/
theorem Monic.resultant_derivative_degree_bounds (hf : f.Monic) :
    f.resultant f.derivative f.natDegree (f.natDegree - 1) =
      f.resultant f.derivative := by
  conv_lhs =>
    rw [← Nat.add_sub_of_le (natDegree_derivative_le f)]
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.coeff_natDegree, one_pow, one_mul]

/-- A monic polynomial has zero discriminant exactly when it is inseparable. -/
theorem Monic.discr_eq_zero_iff_not_separable (hf : f.Monic) :
    f.discr = 0 ↔ ¬f.Separable := by
  have hres : f.resultant f.derivative =
      (-1 : F) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr :=
    hf.resultant_derivative_degree_bounds.symm.trans hf.resultant_deriv
  have hz : f.resultant f.derivative = 0 ↔ f.discr = 0 := by
    rw [hres, mul_eq_zero]
    simp
  rw [← hz, resultant_eq_zero_iff, separable_def]
  simp [hf.ne_zero]

/-- The discriminant criterion for separability has no positive-degree restriction. -/
theorem Monic.discr_ne_zero_iff_separable (hf : f.Monic) :
    f.discr ≠ 0 ↔ f.Separable := by
  rw [ne_eq, hf.discr_eq_zero_iff_not_separable, not_not]

/-- Over a perfect field, the discriminant detects repeated irreducible factors. -/
theorem Monic.discr_eq_zero_iff_not_squarefree [PerfectField F] (hf : f.Monic) :
    f.discr = 0 ↔ ¬Squarefree f := by
  rw [hf.discr_eq_zero_iff_not_separable, PerfectField.separable_iff_squarefree]

/-- Over a perfect field, a monic polynomial has nonzero discriminant iff it is squarefree. -/
theorem Monic.discr_ne_zero_iff_squarefree [PerfectField F] (hf : f.Monic) :
    f.discr ≠ 0 ↔ Squarefree f := by
  rw [hf.discr_ne_zero_iff_separable, PerfectField.separable_iff_squarefree]

end Polynomial
