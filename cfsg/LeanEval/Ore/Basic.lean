module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Basic.Finite.Defs

/-!
# Ore conjecture: basic transfer lemmas

`commutatorSet G = Set.univ` ("every element is a commutator") transfers along isomorphisms and
surjective homomorphisms.
-/

public section

namespace CFSG.LeanEval.Ore

/-- If `f : G →* H` is surjective and every element of `G` is a commutator, then every element of `H` is. -/
theorem commutatorSet_eq_univ_of_surjective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (h : commutatorSet G = Set.univ) :
    commutatorSet H = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ commutatorSet G := h ▸ Set.mem_univ x
  obtain ⟨a, b, hab⟩ := mem_commutatorSet_iff.1 hx
  exact mem_commutatorSet_iff.2 ⟨f a, f b, by rw [← map_commutatorElement, hab]⟩

/-- `commutatorSet G = univ` transfers along a group isomorphism `G ≃* H`. -/
theorem commutatorSet_eq_univ_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : commutatorSet H = Set.univ) : commutatorSet G = Set.univ :=
  commutatorSet_eq_univ_of_surjective e.symm.toMonoidHom e.symm.surjective h

/-- Non-commutativity transfers along a group isomorphism. -/
theorem not_isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : ¬ IsMulCommutative G) : ¬ IsMulCommutative H := by
  intro hH
  refine h ⟨⟨fun a b => e.injective ?_⟩⟩
  rw [map_mul, map_mul]
  exact hH.is_comm.comm (e a) (e b)

/-- Finiteness transfers along a group isomorphism. -/
theorem finite_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) [Finite G] :
    Finite H :=
  Finite.of_equiv G e.toEquiv

end CFSG.LeanEval.Ore
