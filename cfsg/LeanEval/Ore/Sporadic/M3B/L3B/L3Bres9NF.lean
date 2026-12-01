module

public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9Defs
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF1
public import LeanEval.Ore.Sporadic.M3B.L3B.L3Bres9NF4

/-!
# `cover_nonfree`: the non-free Jordan case of the `L3Bres9` cover datum
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- (leaf, non-free case; the main data leaf, see `BLUEPRINT-H9even.md` §5) `ρ g₃` of Jordan type
`(6,2)` or `(6,0)`.  Same conclusion with `T` an involution of `ρ(H0)` commuting with
`ρ g₃ ρ g₂` and `rk (T-1) = 8` or `T = -1` (the `T = -1` option never occurs).

True by CTblLib (all of `9a,9b,18a-e,36a-d` meet `2B`); proof: cover by a finite table over the
conjugacy classes of pairs `(A, D)`, `A ∈ P̄` non-free, `D ∈ C_{2.Suz}(A)` a 2-element, together
with the splitting `Ã³ = 1` for type `(6,0)` (so `q(b) ≠ 0` is forced by `g₃³ ≠ 1`). -/
theorem cover_nonfree (hker : rhoH0.ker = QQ.subgroupOf H0) (G3 G2 : H0)
    (hc : G3 * G2 = G2 * G3) (hbw : tbw ∈ Subgroup.zpowers (G3 : Gmat)) (ho : orderOf G3 = 9)
    (hb : ∃ b : ℕ, orderOf G2 = 2 ^ b) (hFJ : ¬ FreeJordan G3)
    (hres : ¬ TwoPartDirect G2) : CoverDatum (G3 * G2) :=
  cover_nonfree_glue hker G3 G2 hc hbw ho hb hFJ hres

end CFSG.LeanEval.Ore.M
