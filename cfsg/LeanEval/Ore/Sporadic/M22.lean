module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Mathieu.M22
import LeanEval.Ore.Sporadic.M22Cert

/-!
# Ore's conjecture for the sporadic group `M22`

Every element of `M22` (order 443520, native carrier
`CFSG.Blueprint.NativeSporadic.M22`) is a commutator.

Route: a faithful permutation action of degree 22 with a large-subgroup (point-stabiliser) transversal certificate, via `ore_of_trans`.

Reference: ATLAS of Finite Groups (Conway et al., 1985), p. 39; Ore, *Some remarks on
commutators* (1951).
-/

public section

namespace CFSG.LeanEval.Ore

open Equiv Sporadic CFSG.Sporadic.Mathieu

attribute [local instance] commutatorElement

open CFSG.Blueprint.NativeSporadic in
/-- Ore's conjecture for the sporadic group `M22`, in its native carrier. -/
theorem ore_sporadic_M22 [Finite (Carrier .M22)] [IsSimpleGroup (Carrier .M22)]
    (hnc : ¬ IsMulCommutative (Carrier .M22)) :
    commutatorSet (Carrier .M22) = Set.univ :=
  ore_of_trans (n := 22) (k := 3) (N := 443520) (M := 960) (by norm_num) (by norm_num)
    CFSG.Blueprint.NativeSporadic.M22 (le_of_eq card_M22) (by norm_num) m22gA m22gB
    m22a.2 m22b.2 M22Cert.D (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) M22Cert.ok

end CFSG.LeanEval.Ore
