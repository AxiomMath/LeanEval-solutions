module

public import LeanEval.Ore.Sporadic.MLoc.CgenSplit
public import LeanEval.Ore.Sporadic.MLoc.CgL2

/-!
# `CgenClassif` from the named root lemmas

`CgL2` is proved (`cgL2`); the other roots stay as named hypotheses so each discharges
independently: `CgL0` (c5111ca2), `CgL3root` (c5111ca2), `CgL3B` (21e0a737 / dbec1ebe), `CgL5B`
(dc11a2f2), `CgL7`, `CgL11`, `CgLp 13/17/19/23/31/47` (c5111ca2).
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

/-- The body of `CgenClassif` (see `MLoc/CgenDerive`), from the root lemmas, with `CgL2` proved. -/
theorem cgenClassif_body_of_roots (h0 : CgL0) (h3r : CgL3root) (h3B : CgL3B) (h5B : CgL5B)
    (h7 : CgL7) (h11 : CgL11) (h13 : CgLp 13 {13, 26, 104}) (h17 : CgLp 17 {17, 34})
    (h19 : CgLp 19 {19, 38}) (h23 : CgLp 23 ∅) (h31 : CgLp 31 {31, 62})
    (h47 : CgLp 47 {47, 94}) :
    ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) →
      ¬ GoodRoot g → ¬ IsConj g (g * tGmat) →
      orderOf g ∈ ({13, 17, 19, 25, 26, 27, 31, 34, 38, 47, 50, 54, 62, 94, 104} : Finset ℕ) :=
  cgenClassif_of_split h0 cgL2 h3r h3B h5B h7 h11 h13 h17 h19 h23 h31 h47

end CFSG.LeanEval.Ore.M
