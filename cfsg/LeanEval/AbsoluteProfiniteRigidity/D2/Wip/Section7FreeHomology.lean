module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7PowerAbelianizationWitness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

@[expose] public section

/-!
# Two homology directions in a noncyclic free group

This removes the remaining free-group homology calculation from the
compact-core branch.  Two distinct free generators can be sent to the two
standard integral coordinates, and the resulting map factors through the
abelianization.
-/

namespace Submission.Section7FreeHomology

open Submission.Section7PowerAbelianizationWitness

noncomputable section

universe u

/-- Send two distinguished free generators to the two integral coordinate
vectors and every other generator to one. -/
def freeGroupTwoCoordinateHom {X : Type u} (i j : X) :
    FreeGroup X →* Multiplicative (Fin 2 → ℤ) := by
  classical
  exact FreeGroup.lift fun x ↦
    if x = i then Multiplicative.ofAdd (Pi.single 0 1)
    else if x = j then Multiplicative.ofAdd (Pi.single 1 1)
    else 1

theorem freeGroupTwoCoordinateHom_surjective
    {X : Type u} {i j : X} (hij : i ≠ j) :
    Function.Surjective (freeGroupTwoCoordinateHom i j) := by
  intro y
  refine ⟨(FreeGroup.of i) ^ (y.toAdd 0) *
      (FreeGroup.of j) ^ (y.toAdd 1), ?_⟩
  apply Multiplicative.toAdd.injective
  funext k
  fin_cases k <;>
    simp [freeGroupTwoCoordinateHom, hij, Ne.symm hij]

/-- A free group on at least two generators has two integral homology
directions. -/
theorem hasTwoIntegralHomologyDirections_of_isFreeGroup_generators_nontrivial
    (G : Type u) [Group G] [IsFreeGroup G]
    [Nontrivial (IsFreeGroup.Generators G)] :
    HasTwoIntegralHomologyDirections G := by
  obtain ⟨i, j, hij⟩ :=
    exists_pair_ne (IsFreeGroup.Generators G)
  let r : G →* Multiplicative (Fin 2 → ℤ) :=
    (freeGroupTwoCoordinateHom i j).comp
      (IsFreeGroup.toFreeGroup G).toMonoidHom
  have hr : Function.Surjective r :=
    (freeGroupTwoCoordinateHom_surjective hij).comp
      (IsFreeGroup.toFreeGroup G).surjective
  refine ⟨Abelianization.lift r, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hr y
  exact ⟨Abelianization.of x, by
    simpa only [Abelianization.lift_apply_of] using hx⟩

/-- If a free group is noncommutative, its basis cannot have zero or one
element. -/
theorem generators_nontrivial_of_isFreeGroup_of_not_mul_commutative
    (G : Type u) [Group G] [IsFreeGroup G]
    (hcomm : ¬ IsMulCommutative G) :
    Nontrivial (IsFreeGroup.Generators G) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hsub
  apply hcomm
  let X := IsFreeGroup.Generators G
  letI : Subsingleton X := hsub
  have hfree : IsMulCommutative (FreeGroup X) := by
    rcases isEmpty_or_nonempty X with hempty | hnonempty
    · letI : IsEmpty X := hempty
      letI : Subsingleton (FreeGroup X) := inferInstance
      constructor
      constructor
      intro a b
      exact Subsingleton.elim _ _
    · letI : Nonempty X := hnonempty
      letI : Unique X :=
        uniqueOfSubsingleton (Classical.choice hnonempty)
      let e := FreeGroup.mulEquivIntOfUnique (α := X)
      constructor
      constructor
      intro a b
      apply e.injective
      simp only [map_mul]
      exact mul_comm (e a) (e b)
  let e : G ≃* FreeGroup X := IsFreeGroup.toFreeGroup G
  constructor
  constructor
  intro a b
  apply e.injective
  simpa only [map_mul] using hfree.is_comm.comm (e a) (e b)

/-- In particular, every noncommutative free group has two integral
homology directions. -/
theorem hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative
    (G : Type u) [Group G] [IsFreeGroup G]
    (hcomm : ¬ IsMulCommutative G) :
    HasTwoIntegralHomologyDirections G := by
  letI : Nontrivial (IsFreeGroup.Generators G) :=
    generators_nontrivial_of_isFreeGroup_of_not_mul_commutative G hcomm
  exact
    hasTwoIntegralHomologyDirections_of_isFreeGroup_generators_nontrivial G

/-- An infinite group with finite abelianization cannot itself be
commutative: for a commutative group the canonical map to the
abelianization is an equivalence. -/
theorem not_mul_commutative_of_infinite_of_finite_abelianization
    (G : Type u) [Group G] [Infinite G]
    [Finite (Abelianization G)] :
    ¬ IsMulCommutative G := by
  intro hcomm
  letI : IsMulCommutative G := hcomm
  letI : CommGroup G := IsMulCommutative.instCommGroup
  letI : Finite G :=
    (Abelianization.equivOfComm : G ≃* Abelianization G).finite_iff.mpr
      inferInstance
  exact Infinite.false (inferInstance : Infinite G)

/-- In particular, the trivial-abelianization exceptional case is
noncommutative as soon as the group is infinite. -/
theorem not_mul_commutative_of_infinite_of_abelianization_subsingleton
    (G : Type u) [Group G] [Infinite G]
    (hsub : Subsingleton (Abelianization G)) :
    ¬ IsMulCommutative G := by
  letI : Subsingleton (Abelianization G) := hsub
  letI : Finite (Abelianization G) := Finite.of_subsingleton
  exact not_mul_commutative_of_infinite_of_finite_abelianization G

/-- The order-three exceptional abelianization case is likewise
noncommutative for an infinite group. -/
theorem not_mul_commutative_of_infinite_of_abelianization_natCard_three
    (G : Type u) [Group G] [Infinite G]
    (hcard : Nat.card (Abelianization G) = 3) :
    ¬ IsMulCommutative G := by
  letI : Finite (Abelianization G) :=
    Nat.finite_of_card_ne_zero (by omega)
  exact not_mul_commutative_of_infinite_of_finite_abelianization G

/-- Either exceptional abelianization appearing in the Section 7 split
forces noncommutativity. -/
theorem not_mul_commutative_of_infinite_of_exceptional_abelianization
    (G : Type u) [Group G] [Infinite G]
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    ¬ IsMulCommutative G := by
  rcases hexceptional with hsub | hcard
  · exact
      not_mul_commutative_of_infinite_of_abelianization_subsingleton G hsub
  · exact
      not_mul_commutative_of_infinite_of_abelianization_natCard_three G hcard

/-- Consequently, an infinite free group in either exceptional
abelianization case already has the two integral homology directions needed
by the compact-core branch. -/
theorem hasTwoIntegralHomologyDirections_of_isFreeGroup_of_exceptional_abelianization
    (G : Type u) [Group G] [Infinite G] [IsFreeGroup G]
    (hexceptional : Subsingleton (Abelianization G) ∨
      Nat.card (Abelianization G) = 3) :
    HasTwoIntegralHomologyDirections G :=
  hasTwoIntegralHomologyDirections_of_isFreeGroup_of_not_mul_commutative G
    (not_mul_commutative_of_infinite_of_exceptional_abelianization
      G hexceptional)

/-- Two integral homology directions are invariant under abstract group
equivalence. -/
theorem hasTwoIntegralHomologyDirections_of_mulEquiv
    {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) (htwo : HasTwoIntegralHomologyDirections G) :
    HasTwoIntegralHomologyDirections H := by
  rcases htwo with ⟨q, hq⟩
  refine ⟨q.comp e.symm.abelianizationCongr.toMonoidHom, ?_⟩
  exact hq.comp e.symm.abelianizationCongr.surjective

end

end Submission.Section7FreeHomology
