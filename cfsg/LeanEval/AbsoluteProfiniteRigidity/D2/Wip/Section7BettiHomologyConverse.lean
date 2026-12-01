module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7BettiHomology

@[expose] public section

/-!
# Two homology directions recover the integral first Betti bound

The existing compact-core interface converts a lower bound on the integral
first Betti number into a quotient of the abelianization onto `ℤ²`.  This
file proves the converse.  Thus the rank formulation and the concrete
two-coordinate formulation are equivalent for finitely generated groups.
-/

namespace Submission.Section7BettiHomologyConverse

open Submission.Section7BettiHomology
open Submission.Section7PowerAbelianizationWitness

noncomputable section

universe u

/-- A surjection from the abelianization onto `ℤ²` forces integral first
Betti number at least two. -/
theorem two_le_integralFirstBettiNumber_of_hasTwoIntegralHomologyDirections
    (G : Type u) [Group G] [Group.FG G]
    (htwo : HasTwoIntegralHomologyDirections G) :
    2 ≤ integralFirstBettiNumber G := by
  let A := Additive (Abelianization G)
  let Q := TorsionFreeIntegralHomology G
  rcases htwo with ⟨q, hq⟩
  let qAdd : A →+ (Fin 2 → ℤ) := {
    toFun := fun x ↦ (q x.toMul).toAdd
    map_zero' := by simp
    map_add' := by
      intro x y
      change (q (x.toMul * y.toMul)).toAdd =
        (q x.toMul).toAdd + (q y.toMul).toAdd
      rw [map_mul]
      rfl
  }
  have hqAdd : Function.Surjective qAdd := by
    intro y
    obtain ⟨x, hx⟩ := hq (Multiplicative.ofAdd y)
    refine ⟨Additive.ofMul x, ?_⟩
    exact congrArg Multiplicative.toAdd hx
  have htorsion : AddCommGroup.torsion A ≤ qAdd.ker := by
    have hmap := AddCommGroup.le_comap_torsion qAdd
    have htarget : AddCommGroup.torsion (Fin 2 → ℤ) = ⊥ :=
      AddCommGroup.isAddTorsionFree_iff_torsion_eq_bot.mp inferInstance
    intro x hx
    change qAdd x = 0
    have hx' := hmap hx
    rw [htarget] at hx'
    change qAdd x ∈ (⊥ : AddSubgroup (Fin 2 → ℤ)) at hx'
    simpa using hx'
  let qbar : Q →+ (Fin 2 → ℤ) :=
    QuotientAddGroup.lift (AddCommGroup.torsion A) qAdd htorsion
  have hqbar : Function.Surjective qbar :=
    QuotientAddGroup.lift_surjective_of_surjective
      (AddCommGroup.torsion A) qAdd hqAdd htorsion
  have hof : Function.Surjective
      (Abelianization.of : G →* Abelianization G) :=
    QuotientGroup.mk_surjective
  letI : Group.FG (Abelianization G) :=
    Group.fg_of_surjective hof
  letI : AddGroup.FG A :=
    AddGroup.fg_iff_mul_fg.mpr
      (inferInstance : Group.FG (Abelianization G))
  letI : Module.Finite ℤ A := AddMonoid.FG.to_moduleFinite_int
  letI : Module.Finite ℤ Q := by infer_instance
  have hqbarLin : Function.Surjective qbar.toIntLinearMap := hqbar
  have hrank :=
    LinearMap.finrank_le_finrank_of_surjective hqbarLin
  simpa [integralFirstBettiNumber, Q] using hrank

/-- For finitely generated groups, the concrete two-coordinate homology
condition is exactly the conventional integral-Betti-number bound. -/
theorem hasTwoIntegralHomologyDirections_iff_two_le_integralFirstBettiNumber
    (G : Type u) [Group G] [Group.FG G] :
    HasTwoIntegralHomologyDirections G ↔
      2 ≤ integralFirstBettiNumber G := by
  constructor
  · exact
      two_le_integralFirstBettiNumber_of_hasTwoIntegralHomologyDirections G
  · exact
      hasTwoIntegralHomologyDirections_of_two_le_integralFirstBettiNumber G

end

end Submission.Section7BettiHomologyConverse
