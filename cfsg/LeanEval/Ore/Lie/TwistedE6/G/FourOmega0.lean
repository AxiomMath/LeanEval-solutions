module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega2
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Sigma
public import LeanEval.Ore.Lie.TwistedE6.G.SU6Mem

/-!
# ²E₆(4): the Weyl lift `ω_β` of the reflection in the highest root commutes with `SU₆`

`ω_β = Nw θ sbWord` (reduced relative word of `s_β`, length 15).  It commutes with the simple root
elements of the `A₅` (`E₆` nodes `0, 2, 3, 4, 5`), hence with `su6phi`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts
open scoped MatrixGroups

/-- the reduced relative word of `s_β`, `β` the highest root of `E₆` -/
@[expose] def sbWord : List (Fin (Tag.rank .F4)) := [0, 1, 2, 3, 1, 2, 0, 1, 2, 3, 0, 1, 2, 1, 0]

/-- its `E₆` expansion -/
@[expose] def sbE : List (Fin (Tag.rank .E6)) :=
  [1, 3, 2, 4, 0, 5, 3, 2, 4, 1, 3, 2, 4, 0, 5, 1, 3, 2, 4, 3, 1]

theorem flatMap_sb : sbWord.flatMap relE = sbE := by decide +kernel

theorem okB_0p : ConjOK sbE 0 true 0 true 1 := by decide +kernel
theorem okB_0m : ConjOK sbE 0 false 0 false 1 := by decide +kernel
theorem okB_2p : ConjOK sbE 2 true 2 true 1 := by decide +kernel
theorem okB_2m : ConjOK sbE 2 false 2 false 1 := by decide +kernel
theorem okB_3p : ConjOK sbE 3 true 3 true 1 := by decide +kernel
theorem okB_3m : ConjOK sbE 3 false 3 false 1 := by decide +kernel
theorem okB_4p : ConjOK sbE 4 true 4 true 1 := by decide +kernel
theorem okB_4m : ConjOK sbE 4 false 4 false 1 := by decide +kernel
theorem okB_5p : ConjOK sbE 5 true 5 true 1 := by decide +kernel
theorem okB_5m : ConjOK sbE 5 false 5 false 1 := by decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
