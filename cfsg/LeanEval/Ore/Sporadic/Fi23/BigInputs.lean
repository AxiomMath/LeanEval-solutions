module

public import LeanEval.Ore.Sporadic.Fi23.AMatch
public import LeanEval.Ore.Sporadic.Fi23.HclsWire
public import LeanEval.Ore.Sporadic.Fi23.PairAll

/-!
# Fi23 assembly: the results (sorry-free)

The class certificates `hcls_wire` (`HclsWire.lean`) and pair certificates `hpair_nt` (`PairAll.lean`) combine with the
class sum `SumOK A` and the matching with the ATLAS centraliser orders (`AMatch.lean`).
`fi23_ore_J` follows by `Asm.fi23_ore_asm_nt`; `fi23_class_data_J` is Fi24-D's `fi23_class_data`.
-/

set_option maxRecDepth 100000

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Wit CFSG.Sporadic.Fi23

/-- Every element of the Fi23 group `J` is a commutator. -/
theorem fi23_ore_J : commutatorSet J = Set.univ :=
  fi23_ore_asm_nt A hcls_wire hpair_nt sumOK

/-- Fi24-D's `fi23_class_data`: 98 pairwise non-conjugate elements of `J` with the ATLAS centraliser bounds. -/
theorem fi23_class_data_J : ∃ r : Fin 98 → J, (∀ a b, a ≠ b → ¬ IsConj (r a) (r b)) ∧
    ∀ j : Fin 98, Nat.card (Subgroup.centralizer ({r j} : Set J)) ≤ atlasCent.getD j 1 :=
  classData_J_nt A hcls_wire hpair_nt sigma sigma_inj sigma_ne sigma_match atlas_id

end CFSG.LeanEval.Ore.Fi23S.Asm
