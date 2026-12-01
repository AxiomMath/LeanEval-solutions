module

public import CFSG.Blueprint.NativeSporadic
import LeanEval.Ore.Sporadic.Co1.Final
import LeanEval.Ore.Sporadic.Criteria
public import CFSG.Sporadic.Co1Block.Co1Equiv

/-! # Ore's conjecture for Co₁

Every element of the sporadic group Co₁ (in its native carrier `Carrier .Co1`) is a commutator. Route: transport along `co1MatEquiv` to the 24-dimensional matrix model `GA`, where the Ore property comes from the class-by-class commutator certificate of `Co1.Final` (centraliser-order class cover). Reference: ATLAS of Finite Groups; see BLUEPRINT.md (sporadic certificates).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic CFSG.Sporadic.Co1Block CFSG.Sporadic.Co1Schreier

/-- Every element of the native carrier of `Co₁` is a commutator. -/
theorem co1_mem_commutatorSet (g : Co1) : g ∈ commutatorSet Co1 := by
  have h : co1MatEquiv g ∈ commutatorSet ↥GA := by
    rw [Co1S.commutatorSet_GA]; trivial
  obtain ⟨a, b, hab⟩ := h
  refine ⟨co1MatEquiv.symm a, co1MatEquiv.symm b, ?_⟩
  apply co1MatEquiv.injective
  rw [← hab]
  simp only [commutatorElement_def, map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- Ore's conjecture for the sporadic group `Co1`, in its native carrier. -/
theorem ore_sporadic_Co1 [Finite (Carrier .Co1)] [IsSimpleGroup (Carrier .Co1)]
    (hnc : ¬ IsMulCommutative (Carrier .Co1)) :
    commutatorSet (Carrier .Co1) = Set.univ :=
  Set.eq_univ_of_forall fun g => co1_mem_commutatorSet g

end CFSG.LeanEval.Ore
