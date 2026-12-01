module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.I104Id1
public import LeanEval.Ore.Sporadic.MLoc.NonReal.Asm104

/-!
# NonReal: elements of order 104

`nonreal_104`: every element of order 104 of `Gmat` that is not conjugate into `HmatG` is a commutator, by `mem_of_data_104` applied to the verified data `w104_*` (identities from `I104P`, powers from `I104Id0`, `I104Id1`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.NonReal.I104

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

attribute [local instance] commutatorElement

open CFSG.LeanEval.Ore.M

/-- Every element of order 104 of `Gmat` not conjugate into `HmatG` is a commutator. -/
theorem nonreal_104 : ∀ g : Gmat, orderOf g = 104 → (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
    g ∈ commutatorSet Gmat :=
  mem_of_data_104 (gw w104_G0) (gw w104_Cs) (gw w104_N35) (gw w104_N75) (gw w104_N63)
    (gw w104_W) (gw w104_E3) (gw w104_G) (gw w104_Cgc) hG0 hCs hG08 hN35 hN75 hN63 hW hWx hWy
    hE hE1 hEs hEy mem_G hg1o hCg hg18

end CFSG.LeanEval.Ore.M.NonReal.I104
