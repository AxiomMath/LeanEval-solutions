module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleAbelianization

@[expose] public section

/-! # No periodic primitive conjugacy class for the sister monodromy -/

namespace Submission.SisterMonodromyAperiodic

open SisterBundleCyclicCovers SisterBundleMappingTorus SisterBundleAbelianization

/-- No positive power of the sister homology matrix fixes a nonzero vector. -/
theorem eq_zero_of_monodromy_fixed {d : ℕ} (hd : 0 < d) (v : Fin 2 → ℤ)
    (h : Matrix.toLin' (sisterMonodromy ^ d) v = v) : v = 0 := by
  have hthree : Matrix.toLin' (sisterMonodromy ^ (d + d + d)) v = v := by
    rw [pow_add, pow_add, Matrix.toLin'_mul_apply, Matrix.toLin'_mul_apply, h, h, h]
  have hz : Matrix.toLin' (sisterMonodromy ^ (d + d + d) - 1) v = 0 := by
    simp only [map_sub, LinearMap.sub_apply, Matrix.toLin'_one, LinearMap.id_apply,
      hthree, sub_self]
  apply sisterMonodromy_pow_sub_one_toLin_injective (by omega : 3 ≤ d + d + d)
  simpa only [map_zero] using hz

/-- No positive power has a nonzero vector with eigenvalue minus one either. -/
theorem eq_zero_of_monodromy_neg_fixed {d : ℕ} (hd : 0 < d) (v : Fin 2 → ℤ)
    (h : Matrix.toLin' (sisterMonodromy ^ d) v = -v) : v = 0 := by
  apply eq_zero_of_monodromy_fixed (by omega : 0 < d + d) v
  rw [pow_add, Matrix.toLin'_mul_apply, h, map_neg, h, neg_neg]

/-- Periodic conjugacy under a positive power forces trivial exponent sums. -/
theorem exponent_eq_zero_of_periodic_conjugacy {d : ℕ} (hd : 0 < d)
    (x : FibreGroup) (h : IsConj ((sisterMonodromyAut ^ d) x) x) :
    (fibreExponent x).toAdd = 0 := by
  apply eq_zero_of_monodromy_fixed hd
  rw [← fibreExponent_sisterMonodromyAut_pow_apply]
  exact congrArg Multiplicative.toAdd (isConj_iff_eq.mp (fibreExponent.map_isConj h))

/-- The same obstruction holds for conjugacy to the inverse. -/
theorem exponent_eq_zero_of_inverse_periodic_conjugacy {d : ℕ} (hd : 0 < d)
    (x : FibreGroup) (h : IsConj ((sisterMonodromyAut ^ d) x) x⁻¹) :
    (fibreExponent x).toAdd = 0 := by
  apply eq_zero_of_monodromy_neg_fixed hd
  rw [← fibreExponent_sisterMonodromyAut_pow_apply]
  simpa only [map_inv, toAdd_inv] using
    congrArg Multiplicative.toAdd (isConj_iff_eq.mp (fibreExponent.map_isConj h))

/-- Every automorphic image of a free generator has nonzero exponent sums. -/
theorem exponent_primitive_ne_zero (e : MulAut FibreGroup) (i : Fin 2) :
    (fibreExponent (e (FreeGroup.of i))).toAdd ≠ 0 := by
  intro hz
  let q := fibreExponent.comp e.symm.toMonoidHom
  have h := fibreHom_apply_linearization q (e (FreeGroup.of i))
  rw [hz, map_zero] at h
  have hgen : (fibreExponent (FreeGroup.of i)).toAdd = 0 := by
    simpa only [q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      e.symm_apply_apply] using h
  have hi := congrFun hgen i
  simpa [fibreExponent] using hi

/-- The exact sister monodromy has no periodic primitive conjugacy class,
including reversal. This is the rank-two free-factor obstruction. -/
theorem primitive_not_periodic {d : ℕ} (hd : 0 < d)
    (e : MulAut FibreGroup) (i : Fin 2) :
    ¬ IsConj ((sisterMonodromyAut ^ d) (e (FreeGroup.of i))) (e (FreeGroup.of i)) ∧
    ¬ IsConj ((sisterMonodromyAut ^ d) (e (FreeGroup.of i))) (e (FreeGroup.of i))⁻¹ := by
  constructor
  · intro h
    exact exponent_primitive_ne_zero e i (exponent_eq_zero_of_periodic_conjugacy hd _ h)
  · intro h
    exact exponent_primitive_ne_zero e i
      (exponent_eq_zero_of_inverse_periodic_conjugacy hd _ h)

end Submission.SisterMonodromyAperiodic
