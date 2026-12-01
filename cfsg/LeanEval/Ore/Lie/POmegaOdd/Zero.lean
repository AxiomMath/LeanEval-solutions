module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaOdd.Torus

/-!
# POmegaOdd: the degenerate rank-zero case

The group `GL (Ix 0) K` is commutative (`GL_ix_zero_comm`), so `Ω` of the rank-zero odd quadratic form is trivial (`omega_zero'`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

instance : Unique (Ix 0) where
  default := .inr (.inr ())
  uniq := by
    rintro (i | i | ⟨⟩)
    · exact i.elim0
    · exact i.elim0
    · rfl

theorem GL_ix_zero_comm {K : Type} [Field K] (A B : GL (Ix 0) K) : A * B = B * A := by
  ext a b
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
    Fintype.sum_unique, mul_comm]
  simp [Subsingleton.elim a default, Subsingleton.elim b default]

theorem omega_zero' (K : Type) [Field K] {g : GL (Ix 0) K}
    (hg : g ∈ StatedOmega (StatedQuadOdd 0 K)) : g = 1 := by
  rw [statedOmega_eq_IsoGrp] at hg
  have : ⁅IsoGrp (StatedQuadOdd 0 K), IsoGrp (StatedQuadOdd 0 K)⁆ ≤ ⊥ := by
    refine Subgroup.closure_le _ |>.mpr ?_
    rintro _ ⟨a, _, b, _, rfl⟩
    show a * b * a⁻¹ * b⁻¹ ∈ (⊥ : Subgroup _)
    rw [Subgroup.mem_bot, GL_ix_zero_comm a b]
    group
  exact Subgroup.mem_bot.1 (this hg)

end CFSG.LeanEval.Ore
