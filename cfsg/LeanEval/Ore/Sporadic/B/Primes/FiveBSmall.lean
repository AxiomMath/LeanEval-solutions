module

public import LeanEval.Ore.Sporadic.B5B.CardC
public import LeanEval.Ore.Sporadic.B5B.Link

/-!
# B: primes not dividing `|C_B(zFive)|`

From the unconditional `FiveLift` (`B5B.Link`) and `|C_{Gmat}(gz)| = 5^7 · 1209600`:
a prime `p ∤ 5^7 · 1209600` does not divide `|C_B(zFive)|`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal CFSG.Monster.Tri
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Blueprint CFSG.Monster.B CFSG.LeanEval.Ore.BM
open CFSG.Monster.B.Pinned (zFive)

/-- a prime `p ∤ 5^7 · 1209600` does not divide `|C_B(zFive)|`. -/
theorem fiveB_not_dvd_of_not_dvd {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 5 ^ 7 * 1209600) :
    ¬ p ∣ Nat.card (Subgroup.centralizer ({zFive} : Set CFSG.Blueprint.NativeSporadic.B)) := by
  haveI : Finite Gmat := CFSG.LeanEval.Ore.M.C5B.finite_Gmat'
  exact CFSG.LeanEval.Ore.M.C5B.B5B.not_dvd_card_C_B_zFive CFSG.LeanEval.Ore.M.C5B.B5B.fiveLift_holds
    CFSG.LeanEval.Ore.M.C5B.Gmat.card_centralizer_gz hp h

/-- `13, 17, 19, 23, 31 ∤ |C_B(zFive)|`. -/
theorem fiveB_not_dvd_small (p : ℕ) (h : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 31) :
    ¬ p ∣ Nat.card (Subgroup.centralizer ({zFive} : Set CFSG.Blueprint.NativeSporadic.B)) := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    exact fiveB_not_dvd_of_not_dvd (by norm_num) (by norm_num)

/-- `47 ∤ |C_B(zFive)|`. -/
theorem fiveB_not_dvd_47 :
    ¬ 47 ∣ Nat.card (Subgroup.centralizer ({zFive} : Set CFSG.Blueprint.NativeSporadic.B)) :=
  fiveB_not_dvd_of_not_dvd (by norm_num) (by norm_num)

end CFSG.LeanEval.Ore
