module

public import LeanEval.Ore.Lie.ExcResidue.TwoData

/-! Concrete reality data for E7(2), E8(2): the Weyl word flips the path; `S R F = R`. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.TwoData

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem hw_E7 : ∀ i k : Fin 7, i ≠ k →
    wordImage Tag.E7 wE7 (pathRoot nodeE7 i k) = pathRoot nodeE7 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

theorem hw_E8 : ∀ i k : Fin 8, i ≠ k →
    wordImage Tag.E8 wE8 (pathRoot nodeE8 i k) = pathRoot nodeE8 (Fin.rev k) (Fin.rev i) := by
  decide +kernel

theorem srf_E7 : twProd (ZMod 2) 6 SE7 * twProd (ZMod 2) 6 RE7 * twProd (ZMod 2) 6 (twFlip SE7) =
    twProd (ZMod 2) 6 RE7 := by
  apply Subtype.ext
  decide +kernel

theorem srf_E8 : twProd (ZMod 2) 7 SE8 * twProd (ZMod 2) 7 RE8 * twProd (ZMod 2) 7 (twFlip SE8) =
    twProd (ZMod 2) 7 RE8 := by
  apply Subtype.ext
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.TwoData
