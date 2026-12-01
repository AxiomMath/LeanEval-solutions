module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Basic

/-!
# Unitriangular subgroups of `GL ι K` with respect to an injective position function
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

/-- Unit upper triangular matrices w.r.t. the position function `p`: entries `(a,b)` with
`p b < p a` vanish and the diagonal is `1`. -/
@[expose] def utMonoid (p : ι → ℤ) (hp : Function.Injective p) : Submonoid (GL ι K) where
  carrier := {g | (∀ a, (g : Matrix ι ι K) a a = 1) ∧
    ∀ a b, p b < p a → (g : Matrix ι ι K) a b = 0}
  one_mem' := by
    refine ⟨fun a => by simp, fun a b hab => ?_⟩
    have : a ≠ b := fun h => by subst h; exact lt_irrefl _ hab
    simp [Matrix.one_apply, this]
  mul_mem' := by
    rintro g h ⟨hg1, hg0⟩ ⟨hh1, hh0⟩
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [hg1, hh1, one_mul]
      · intro c _ hca
        rcases lt_or_gt_of_ne (fun e => hca (hp e)) with h' | h'
        · rw [hg0 a c h', zero_mul]
        · rw [hh0 c a h', mul_zero]
      · simp
    · rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      rcases lt_or_ge (p c) (p a) with h' | h'
      · rw [hg0 a c h', zero_mul]
      · rw [hh0 c b (lt_of_lt_of_le hab h'), mul_zero]

theorem inv_mem_of_finite {G : Type*} [Group G] [Finite G] (M : Submonoid G) {x : G}
    (hx : x ∈ M) : x⁻¹ ∈ M := by
  have h1 : x⁻¹ = x ^ (orderOf x - 1) := by
    have hpos := orderOf_pos x
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [h1]
  exact M.pow_mem hx _

/-- The unitriangular subgroup (finite `K`). -/
@[expose] def utGrp [Finite K] (p : ι → ℤ) (hp : Function.Injective p) : Subgroup (GL ι K) :=
  haveI : Finite (GL ι K) := by
    haveI := Fintype.ofFinite K
    infer_instance
  { utMonoid p hp with
    inv_mem' := fun {_} hx => inv_mem_of_finite (utMonoid p hp) hx }

theorem mem_utGrp [Finite K] (p : ι → ℤ) (hp : Function.Injective p) (g : GL ι K) :
    g ∈ utGrp p hp ↔ (∀ a, (g : Matrix ι ι K) a a = 1) ∧
      ∀ a b, p b < p a → (g : Matrix ι ι K) a b = 0 := Iff.rfl

end CFSG.LeanEval.Ore
