module

public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.Conj2A
public import LeanEval.Ore.Sporadic.MLoc.CgenFinal
public import LeanEval.Ore.Sporadic.MLoc.ResidualB

/-!
# `CgL3B` from `cgL3B_final`, with only the genuinely missing hypotheses

`cgL3B_of I h5 h13three hres : CgL3B` where `I : MainIn bridge_holds`.

Discharged here: `Bridge` (`bridge_holds`), `hC hker hcard hcls` (from `I`), `h2A` (`h2A_uH0`),
`CgL0 CgL7 CgL11` and `CgLp 17/19/23/31/47` (proved, from the `B`-level bounds of
`MLoc/ResidualB`), `CgLp 13` (`cgLp13'`, from `Cg13Three`).

Circularity: `cgLp13` used `CgL3B` only to rule out `3 ∣ o`, but `cgL3B_final` applies `CgLp 13` to
exactly the elements with `3 ∣ o`.  So `CgLp 13` cannot be had before `CgL3B`; the genuinely
missing content is `Cg13Three` (a candidate with `3 ∣ o` has `13 ∤ o`), proved afterwards from
`CgL3B` (`cg13Three_of`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.M3B

/-- **`CgL3B`** from the M-3B bundle and the genuinely missing statements `Hcls5`,
`Cg13Three`, `L3Bres`. -/
theorem CgL3BInst.cgL3B_of (I : MainIn bridge_holds) (h5 : Hcls5) (h13t : Cg13Three)
    (hres : L3Bres) : CgL3B := by
  haveI : Finite CFSG.Blueprint.NativeSporadic.B := CFSG.Monster.B.Pinned.finite_B
  exact cgL3B_final bridge_holds I.eq I.hker I.hcard I.hcls h5 M3B.h2A_uH0 cgL0 cgL7 cgL11
    (cgLp13' cgL0 h13t B13_card_centralizer_le_all)
    (cgLp17 cgL0 B17_card_centralizer_le_all) (cgLp19 B19_card_centralizer_le_all)
    (cgLp23 B23_card_centralizer_le_all) (cgLp31 B31_bound_all) (cgLp47 B47_bound_all) hres

end CFSG.LeanEval.Ore.M
