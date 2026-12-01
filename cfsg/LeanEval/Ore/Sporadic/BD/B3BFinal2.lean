module

public import LeanEval.Ore.Sporadic.BD.B3BFinal
public import LeanEval.Ore.Sporadic.B3B.Layer

/-!
# B-3B: the final instantiation with H3a discharged

`hodd3B_final_H5`: the `3B` row from `H : H5Data B` alone (the 3'-layer is `threePrime_layer`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open CFSG.Blueprint.NativeSporadic

theorem hodd3B_final_H5 (H : CFSG.LeanEval.Ore.B3B.H5Data B)
    (z : B) (hz : IsConj z H.E.zB) :
    ∀ t : B, orderOf t = 3 → ¬ InvA' t →
      ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
        (¬ ∃ k, orderOf g = 3 ^ k) →
        (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) z) → g ∈ commutatorSet B :=
  hodd3B_final_of_conj H (fun hS X hX h1 => CFSG.LeanEval.Ore.B3B.H3a.threePrime_layer hS X hX h1) z hz

end CFSG.LeanEval.Ore.BD.B3B
