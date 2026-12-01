module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Commutator.Basic
import LeanEval.Ore.Alternating.Main

/-!
# Ore's conjecture for alternating groups

For `n ≥ 5` every element of `A_n` is a commutator. Route: Ore/Miller combinatorial argument (cycle-type
factorisations `g = P * Q` with `P, Q` of equal cycle type, which are then conjugate in `Sₙ`, and a
parity/centraliser argument putting the conjugator in `Aₙ`); see Ore, *Some remarks on commutators*
(Proc. AMS 1951) and Miller (1899). The work is in `Alternating/*`.
-/

public section

namespace CFSG.LeanEval.Ore

/-- Every element of `A_n`, `n ≥ 5`, is a commutator (Ore 1951; Miller 1899). -/
theorem ore_alternating (n : ℕ) (hn : 5 ≤ n) :
    commutatorSet (alternatingGroup (Fin n)) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨g, hg⟩ => ?_
  exact Alt.perm_mem_comm (by simpa using hn) hg

end CFSG.LeanEval.Ore
