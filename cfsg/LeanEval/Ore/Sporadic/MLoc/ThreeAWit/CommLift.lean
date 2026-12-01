module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Data

/-!
# Rooted lift data from a commutator of lifts

For a class `r` of `J = Fi24′` of order prime to 3, the lift data `LiftData hG S r m a` can be given by a
commutator `(x * z * x⁻¹ * z⁻¹)` of two elements of `3.Fi24′`: its image `⁅yMc x, yMc z⁆` is a commutator of `M`.
(CTblLib: for the classes `17a, 23a, 23b, 29a, 29b, 35a` every lift to `3.Fi24′` is a commutator there, so
short J-words `x', z'` with `⁅x', z'⁆` in the class and lifts with `(yMc ⁅x,z⁆)^m = ζ^a`, `a = 1, 2`, exist.)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- **Rooted lift data from a commutator of lifts.** -/
theorem liftData_of_comm (hG : Gmat = AutO) (S : MGriess → Prop) (r : CFSG.Sporadic.Fi24.J) (m a : ℕ)
    (hm : ¬ 3 ∣ m) (x z : ↥(commutator (YGroup 4 4 2))) (hconj : IsConj r (yJ (x * z * x⁻¹ * z⁻¹)))
    (hpow : yMc hG (x * z * x⁻¹ * z⁻¹) ^ m = zetaM hG ^ a) : Nonempty (LiftData hG S r m a) :=
  ⟨⟨x * z * x⁻¹ * z⁻¹, hm, hpow, hconj,
    Or.inl ⟨yMc hG x, yMc hG z, by rw [commutatorElement_def]; simp only [map_mul, map_inv]⟩⟩⟩

/-- `OddData` for a class of order prime to 3 from commutator lifts for both roots `ζ, ζ²`. -/
theorem oddData_of_comm (i : Fin 108) (m : ℕ) (hm : ¬ 3 ∣ m)
    (h : ∀ a : ℕ, (a = 1 ∨ a = 2) → ∃ x z : ↥(commutator (YGroup 4 4 2)),
      IsConj (Fi24D.rep i) (yJ (x * z * x⁻¹ * z⁻¹)) ∧
      yMc CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess (x * z * x⁻¹ * z⁻¹) ^ m =
        zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess ^ a) :
    OddData i := by
  unfold OddData
  refine Or.inr ⟨m, fun a ha => ?_⟩
  obtain ⟨x, z, hc, hp⟩ := h a ha
  exact liftData_of_comm _ _ _ m a hm x z hc hp

end CFSG.LeanEval.Ore.M
