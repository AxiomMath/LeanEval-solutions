module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.AbelCore

open Module

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- The restrictions of functionals of an `F₂`-space to a subspace are all the functionals of the
subspace; there are `|W|` of them. -/
theorem card_le_restrictions (W : Submodule (ZMod 2) V) :
    Nat.card W ≤ Nat.card (Set.range (W.subtype.dualMap)) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Fintype W := Fintype.ofFinite W
  have hsurj : Function.Surjective W.subtype.dualMap :=
    LinearMap.dualMap_surjective_of_injective (f := W.subtype) (Submodule.injective_subtype W)
  have hr : Set.range (W.subtype.dualMap) = Set.univ := hsurj.range_eq
  rw [hr, Nat.card_univ]
  haveI : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  haveI : Finite (Dual (ZMod 2) W) :=
    Finite.of_injective (fun f : Dual (ZMod 2) W => (f : W → ZMod 2)) DFunLike.coe_injective
  haveI : Module.Finite (ZMod 2) (Dual (ZMod 2) W) := Module.Finite.of_finite
  haveI : Fintype (Dual (ZMod 2) W) := Fintype.ofFinite _
  have h1 : Fintype.card (Dual (ZMod 2) W) = 2 ^ finrank (ZMod 2) (Dual (ZMod 2) W) := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Dual (ZMod 2) W)
    simpa using this
  have h2 : Fintype.card W = 2 ^ finrank (ZMod 2) W := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    simpa using this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1, h2, Subspace.dual_finrank_eq]

theorem card_dual_eq : Nat.card (Dual (ZMod 2) V) = Nat.card V := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype V := Fintype.ofFinite V
  haveI : Finite (Dual (ZMod 2) V) :=
    Finite.of_injective (fun f : Dual (ZMod 2) V => (f : V → ZMod 2)) DFunLike.coe_injective
  haveI : Fintype (Dual (ZMod 2) V) := Fintype.ofFinite _
  haveI : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  haveI : Module.Finite (ZMod 2) (Dual (ZMod 2) V) := Module.Finite.of_finite
  have h1 : Fintype.card (Dual (ZMod 2) V) = 2 ^ finrank (ZMod 2) (Dual (ZMod 2) V) := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Dual (ZMod 2) V)
    simpa using this
  have h2 : Fintype.card V = 2 ^ finrank (ZMod 2) V := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    simpa using this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h1, h2, Subspace.dual_finrank_eq]

end CFSG.Applications.LeanEval.FiveTransitive.AbelCore
