module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Mathieu.M24
import LeanEval.Ore.Sporadic.M24Cert

/-!
# Ore's conjecture for the sporadic group `M24`

Every element of `M24` (order 244823040, native carrier
`CFSG.Blueprint.NativeSporadic.M24`) is a commutator.

Route: a permutation action of degree 24 with a transversal certificate, via `ore_of_trans`.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 94; Ore, *Some remarks on
commutators* (1951).
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv Sporadic CFSG.Sporadic.Mathieu

attribute [local instance] commutatorElement

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `M24`, in its native carrier. -/
theorem ore_sporadic_M24 [Finite (Carrier .M24)] [IsSimpleGroup (Carrier .M24)]
    (hnc : ¬ IsMulCommutative (Carrier .M24)) :
    commutatorSet (Carrier .M24) = Set.univ :=
  ore_of_trans (n := 24) (k := 5) (N := 244823040) (M := 960) (by norm_num) (by norm_num)
    CFSG.Blueprint.NativeSporadic.M24 (le_of_eq card_M24) (by norm_num) m24gA m24gB
    m24a.2 m24b.2 M24Cert.D (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) M24Cert.ok

end CFSG.LeanEval.Ore
