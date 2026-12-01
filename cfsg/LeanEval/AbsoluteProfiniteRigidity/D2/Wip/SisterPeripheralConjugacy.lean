module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.SisterBundleMappingTorus
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-! The actual peripheral commutator is periodic under sister monodromy. -/

namespace Submission.SisterPeripheralConjugacy

open Submission.SisterBundleMappingTorus

noncomputable section

/-- The boundary commutator of the fixed rank-two fibre basis. -/
def peripheral : FibreGroup :=
  fibreGeneratorA * fibreGeneratorB * fibreGeneratorA⁻¹ * fibreGeneratorB⁻¹

/-- Its image in the abelianization is zero, despite its being nontrivial. -/
theorem peripheral_exponent : (fibreExponent peripheral).toAdd = 0 := by
  simp [peripheral]

theorem peripheral_ne_one : peripheral ≠ 1 := by
  let f : FibreGroup →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]
  intro h
  have hh := congrArg (fun x => f x 0) h
  norm_num [f, peripheral, fibreGeneratorA, fibreGeneratorB, Equiv.swap_apply_def] at hh

/-- Exact boundary conjugator for `a ↦ a⁻³b⁻¹`, `b ↦ a`. -/
theorem sisterMonodromy_peripheral :
    sisterMonodromyAut peripheral =
      (fibreGeneratorA ^ (-3 : ℤ) * fibreGeneratorB⁻¹) * peripheral *
        (fibreGeneratorA ^ (-3 : ℤ) * fibreGeneratorB⁻¹)⁻¹ := by
  simp only [peripheral, sisterMonodromyAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    sisterMonodromyHom, map_mul, map_inv, fibreGeneratorA, fibreGeneratorB,
    FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
  group

/-- Every natural power of monodromy preserves the peripheral conjugacy class. -/
theorem exists_peripheral_conjugator (d : ℕ) :
    ∃ g : FibreGroup, (sisterMonodromyAut ^ d) peripheral = g * peripheral * g⁻¹ := by
  induction d with
  | zero => exact ⟨1, by simp⟩
  | succ d ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨sisterMonodromyAut g * (fibreGeneratorA ^ (-3 : ℤ) * fibreGeneratorB⁻¹), ?_⟩
    rw [pow_succ', MulAut.mul_apply, hg, map_mul, map_mul, map_inv, sisterMonodromy_peripheral]
    group

/-- Every integral peripheral power remains conjugate to itself. -/
theorem peripheral_zpow_periodic (d : ℕ) (n : ℤ) :
    IsConj ((sisterMonodromyAut ^ d) (peripheral ^ n)) (peripheral ^ n) := by
  obtain ⟨g, hg⟩ := exists_peripheral_conjugator d
  apply IsConj.symm
  apply isConj_iff.mpr
  refine ⟨g, ?_⟩
  rw [map_zpow, hg]
  exact map_zpow (MulAut.conj g) peripheral n

/-- Inner twists do not remove the peripheral periodic class. -/
theorem twisted_peripheral_zpow_periodic (d : ℕ) (u : FibreGroup) (n : ℤ) :
    IsConj ((MulAut.conj u * sisterMonodromyAut ^ d) (peripheral ^ n))
      (peripheral ^ n) := by
  have h := peripheral_zpow_periodic d n
  apply IsConj.trans _ h
  apply IsConj.symm
  exact isConj_iff.mpr ⟨u, rfl⟩

end

end Submission.SisterPeripheralConjugacy
