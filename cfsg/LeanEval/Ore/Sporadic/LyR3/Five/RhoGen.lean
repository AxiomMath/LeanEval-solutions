module

public import LeanEval.Ore.Sporadic.LyR3.Five.RhoCheck
public import CFSG.RankThree.Native.LyFiveDataBase

/-!
# Ly 5A: the five generators of `ρ(C(x))` and their inverses, from `Abar`, `Bbar`
-/

public section

namespace CFSG.LeanEval.Ore.LyR3.Rho

open Matrix CFSG.RankThree.Native

theorem rho_gens_ok :
    mxl (rGen 0) = lyFiveAbar ∧
    mxl (rGen 1) = lyFiveBbar * lyFiveAbar * lyFiveBbar ^ 7 ∧
    mxl (rGen 2) = lyFiveBbar ^ 2 * lyFiveAbar * (lyFiveBbar ^ 7) ^ 2 ∧
    mxl (rGen 3) = lyFiveBbar ^ 3 * lyFiveAbar * (lyFiveBbar ^ 7) ^ 3 ∧
    mxl (rGen 4) = lyFiveBbar ^ 4 := by
  unfold lyFiveAbar lyFiveBbar
  decide +kernel

theorem rho_inv_ok : mxl (rGen 0) * mxl (rGen 5) = 1 ∧ mxl (rGen 1) * mxl (rGen 6) = 1 ∧
    mxl (rGen 2) * mxl (rGen 7) = 1 ∧ mxl (rGen 3) * mxl (rGen 8) = 1 ∧
    mxl (rGen 4) * mxl (rGen 9) = 1 := by
  decide +kernel

theorem rho_B7 : lyFiveBbar * lyFiveBbar ^ 7 = 1 := by
  unfold lyFiveBbar
  decide +kernel

end CFSG.LeanEval.Ore.LyR3.Rho
