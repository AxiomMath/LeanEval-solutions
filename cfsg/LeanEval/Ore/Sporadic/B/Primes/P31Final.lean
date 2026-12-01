module

public import LeanEval.Ore.Sporadic.B.Primes.P31Exact
public import LeanEval.Ore.Sporadic.B.Primes.Open

/-!
# `|C_B(s)| ≤ 31` for `s` of order 31, with the 3B input discharged

`tB`, `hcard` come from `BD.B3B.B3B_hcard`.  Remaining inputs: the 5B exclusion `h5B` (named hypothesis,
H_B5B), the 47 witness `t47 x47`, and the 31 witness `t x` (`Slp31.B31_witness_ok`).
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.NativeSporadic Subgroup CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.Monster.B.Pinned

/-- Every element of order 31 in `B` has centraliser of order at most `31`, given the 5B exclusion
and the 47- and 31-witnesses. -/
theorem B31_centralizer_le (t x t47 x47 : B) (ht : orderOf t = 31) (hx : x * t * x⁻¹ = t ^ 9)
    (h47 : orderOf t47 = 47) (hx47 : x47 * t47 * x47⁻¹ = t47 ^ 2)
    (h5B : ¬ 31 ∣ Nat.card (centralizer ({zFive} : Set B))) :
    ∀ s : B, orderOf s = 31 → Nat.card (centralizer ({s} : Set B)) ≤ 31 := by
  obtain ⟨tB, htB, hc⟩ := BD.B3B.B3B_hcard
  exact B31_card_centralizer_le t x ht hx tB htB hc h5B t47 x47 h47 hx47

end CFSG.LeanEval.Ore
