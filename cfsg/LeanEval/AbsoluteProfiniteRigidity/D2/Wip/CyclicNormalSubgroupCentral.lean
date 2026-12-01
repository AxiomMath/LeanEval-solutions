module

public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Group

@[expose] public section

/-! Cyclic normal subgroups in groups with no inverse conjugacy. -/

namespace Submission.CyclicNormalSubgroupCentral

noncomputable section

/-- Every automorphism of an infinite cyclic group fixes or inverts each element. -/
theorem apply_eq_self_or_inv {C : Type*} [Group C] [Infinite C] [IsCyclic C]
    (f : C ≃* C) (x : C) : f x = x ∨ f x = x⁻¹ := by
  let e : C ≃* Multiplicative ℤ := intCyclicMulEquiv.symm
  let a : ℤ ≃+ ℤ := (e.symm.trans (f.trans e)).toAdditive
  rcases Int.addEquiv_eq_refl_or_neg a with h | h
  · left
    apply e.injective
    have hx := DFunLike.congr_fun h (e x)
    change e (f (e.symm (e x))) = e x at hx
    simpa only [MulEquiv.symm_apply_apply] using hx
  · right
    apply e.injective
    have hx := DFunLike.congr_fun h (e x)
    change e (f (e.symm (e x))) = (e x)⁻¹ at hx
    simpa only [MulEquiv.symm_apply_apply, map_inv] using hx

/-- A cyclic normal subgroup is central when finite-order elements and
inverse-conjugate elements are trivial. -/
theorem le_center_of_isCyclic
    {G : Type*} [Group G]
    (htorsion : ∀ g : G, IsOfFinOrder g → g = 1)
    (hnoinv : ∀ x y : G, x * y * x⁻¹ = y⁻¹ → y = 1)
    (C : Subgroup G) [C.Normal] [IsCyclic C] : C ≤ Subgroup.center G := by
  intro c hc
  rw [Subgroup.mem_center_iff]
  intro g
  rcases finite_or_infinite C with hfin | hinf
  · let := hfin
    have hc1 : c = 1 := htorsion c
      (C.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨c, hc⟩ : C)))
    simp [hc1]
  · let := hinf
    rcases apply_eq_self_or_inv (MulAut.conjNormal g) (⟨c, hc⟩ : C) with h | h
    · have hh := congrArg (fun z : C => (z : G)) h
      change g * c * g⁻¹ = c at hh
      calc
        g * c = (g * c * g⁻¹) * g := by group
        _ = c * g := by rw [hh]
    · have hh := congrArg (fun z : C => (z : G)) h
      change g * c * g⁻¹ = c⁻¹ at hh
      simp [hnoinv g c hh]

end

end Submission.CyclicNormalSubgroupCentral
