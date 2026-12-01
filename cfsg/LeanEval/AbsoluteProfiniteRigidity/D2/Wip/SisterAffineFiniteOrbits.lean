module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.AffineFiniteOrbitRigidity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterMonodromyAperiodic

@[expose] public section

namespace Submission.SisterAffineFiniteOrbits

open SisterBundleCyclicCovers SisterMonodromyAperiodic

noncomputable section

/-- The affine permutation of the exponent lattice with linear part a monodromy power. -/
def affineEquiv (d : ℕ) (t : Fin 2 → ℤ) : Equiv (Fin 2 → ℤ) (Fin 2 → ℤ) where
  toFun v := Matrix.toLin' (sisterMonodromy ^ d) v + t
  invFun v := Matrix.toLin' ((sisterMonodromy ^ d)⁻¹) (v - t)
  left_inv v := by
    dsimp only
    have hu : IsUnit (sisterMonodromy ^ d).det := by
      simp [Matrix.det_pow, sisterMonodromy_det]
    rw [add_sub_cancel_right, ← Matrix.toLin'_mul_apply, Matrix.nonsing_inv_mul _ hu]
    simp
  right_inv v := by
    dsimp only
    have hu : IsUnit (sisterMonodromy ^ d).det := by
      simp [Matrix.det_pow, sisterMonodromy_det]
    rw [← Matrix.toLin'_mul_apply, Matrix.mul_nonsing_inv _ hu]
    simp

@[simp] theorem affineEquiv_apply (d : ℕ) (t v : Fin 2 → ℤ) :
    affineEquiv d t v = Matrix.toLin' (sisterMonodromy ^ d) v + t := rfl

/-- Iterating the linear part multiplies the monodromy exponent. -/
theorem monodromy_iterate (d n : ℕ) (v : Fin 2 → ℤ) :
    (Matrix.toLin' (sisterMonodromy ^ d) : (Fin 2 → ℤ) → (Fin 2 → ℤ))^[n] v =
      Matrix.toLin' (sisterMonodromy ^ (d * n)) v := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.mul_succ, pow_add,
        Matrix.toLin'_mul_apply]
      rw [← Matrix.toLin'_mul_apply, ← pow_add, Nat.add_comm, pow_add,
        Matrix.toLin'_mul_apply]

/-- Every finite invariant subset of any positive affine monodromy power has at most one point. -/
theorem card_le_one (d : ℕ) (hd : 0 < d) (t : Fin 2 → ℤ)
    (S : Finset (Fin 2 → ℤ)) (hS : S.map (affineEquiv d t).toEmbedding = S) :
    S.card ≤ 1 := by
  apply AffineFiniteOrbitRigidity.card_le_one_of_aperiodic_differences
    (affineEquiv d t) (Matrix.toLin' (sisterMonodromy ^ d)) _ _ S hS
  · intro x y
    simp only [affineEquiv_apply, add_sub_add_right_eq_sub, map_sub]
  · intro n hn v hv
    rw [monodromy_iterate] at hv
    exact eq_zero_of_monodromy_fixed (Nat.mul_pos hd hn) v hv

end

end Submission.SisterAffineFiniteOrbits
