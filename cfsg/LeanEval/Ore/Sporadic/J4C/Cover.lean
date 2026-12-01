module

public import LeanEval.Ore.Sporadic.J4C.Final
public import LeanEval.Ore.Sporadic.J4C.Special2

/-!
# J4-3A: every element of `C(cE)` is a commutator in `J4`
-/

public section

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4

theorem c_cE_cover :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Quasithin.J4M2.cE} : Set J), g ∈ commutatorSet J :=
  c_cE_cover_special hJ_special5 hJ_special6

end CFSG.LeanEval.Ore.J4C
