module

public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# A closed point of a one-dimensional integral scheme has coheight one
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Lsim.Dense

theorem coheight_eq_one_of_isClosed {C : Scheme.{u}} [IsIntegral C]
    (hdim : topologicalKrullDim C = 1) {y : C} (hy : IsClosed ({y} : Set C)) :
    Order.coheight y = 1 := by
  letI := specializationOrder C
  have hkd : Order.krullDim C = 1 := by
    rw [Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim, hdim]
  have hne : y ≠ genericPoint C := by
    intro h
    have hu : ∀ z : C, z = y := by
      intro z
      have : z ∈ closure {genericPoint C} := by
        rw [(genericPoint_spec C).def]; trivial
      rw [← h, hy.closure_eq] at this
      exact this
    haveI : Subsingleton C := ⟨fun a b => (hu a).trans (hu b).symm⟩
    haveI : Nonempty C := ⟨y⟩
    have := Order.krullDim_eq_zero (α := C)
    rw [hkd] at this
    exact absurd this (by norm_num)
  have hup : (Order.coheight y : WithBot ℕ∞) ≤ 1 :=
    calc (Order.coheight y : WithBot ℕ∞) ≤ Order.krullDim C := Order.coheight_le_krullDim y
      _ = 1 := hkd
  have hlow : (1 : ℕ∞) ≤ Order.coheight y := by
    simpa [show genericPoint C = (⊤ : C) from rfl, Order.coheight_top] using
      Order.coheight_add_one_le (lt_of_le_of_ne le_top hne)
  exact le_antisymm (by exact_mod_cast hup) hlow

end KLOS.Lsim.Dense

end
