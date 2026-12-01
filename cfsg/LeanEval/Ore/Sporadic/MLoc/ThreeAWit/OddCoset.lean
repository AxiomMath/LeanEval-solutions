module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Pow3Lift
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.Base3
public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowClass

/-!
# `OddData` for the 14 odd-centraliser classes of `Fi24′` with `3 ∣ o`

From the 3-part (`pow3_isConj`), the cube-trivial base lifts (`base3`) and `liftDataCoset_of_pow3`.
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

theorem pow3L_three_dvd : ∀ p ∈ pow3L, 3 ∣ Fi24D.ordT p.1 := by
  intro p hp
  simp only [pow3L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem pow3L_base : ∀ p ∈ pow3L, p.2 = 3 ∨ p.2 = 4 ∨ p.2 = 7 := by
  intro p hp
  simp only [pow3L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- **Odd classes with `3 ∣ o`.** -/
theorem oddData_of_pow3 (p : Fin 108 × Fin 108) (hp : p ∈ pow3L) : OddData p.1 := by
  obtain ⟨yc, hyc, hpow⟩ := base3 p.2 (pow3L_base p hp)
  have h3 : 3 ∣ orderOf (Fi24D.rep p.1) := by
    rw [Fi24D.rep_orderOf]; exact pow3L_three_dvd p hp
  unfold OddData
  refine Or.inl (liftDataCoset_of_pow3 _ _ _ h3 yc ?_ hpow)
  rw [Fi24D.rep_orderOf]
  exact (pow3_isConj p hp).symm.trans hyc

end CFSG.LeanEval.Ore.M
