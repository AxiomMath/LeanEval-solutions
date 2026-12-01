module

public import LeanEval.Ore.Sporadic.MLoc.CgenDerive
public import LeanEval.Ore.Sporadic.MLoc.CgenAssemble
public import LeanEval.Ore.Sporadic.MLoc.CgenRoots
public import LeanEval.Ore.Sporadic.MLoc.CgenCent
public import LeanEval.Ore.Sporadic.MLoc.CgenP19
public import LeanEval.Ore.Sporadic.MLoc.CgenP23
public import LeanEval.Ore.Sporadic.MLoc.CgL7
public import LeanEval.Ore.Sporadic.MLoc.CgL3root
public import LeanEval.Ore.Sporadic.MLoc.Cg13.Top
public import LeanEval.Ore.Sporadic.MLoc.Cg17.Top

/-!
# `H_Cgen′` with `CgenClassif` assembled from the root lemmas

Proved roots: `CgL0`, `CgL2`, `CgL7`, `CgL11`, `CgLp 13/17/19/23/31/47` (modulo the
B-level centraliser bounds `hB13 … hB47`, owned by the B-D/C13 workers).  Still named hypotheses:
`CgL3B`, `CgL5B`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint

/-- the body of `CgenClassif`, with all proved roots plugged in -/
theorem cgenClassif_of_all [Finite NativeSporadic.B]  (h3B : CgL3B) (h5B : CgL5B)
    (hB13 : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312)
    (hB17 : ∀ s : NativeSporadic.B, orderOf s = 17 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 68)
    (hB19 : ∀ s : NativeSporadic.B, orderOf s = 19 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 38)
    (hB23 : ∀ s : NativeSporadic.B, orderOf s = 23 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 46)
    (hB31 : ∀ s : NativeSporadic.B, orderOf s = 31 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 31)
    (hB47 : ∀ s : NativeSporadic.B, orderOf s = 47 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 47) :
    CgenClassif := fun g hg hn hgr hc =>
  cgenClassif_body_of_roots cgL0 cgL3root_final h3B h5B cgL7 cgL11 (cgLp13 cgL0 cgL3root_final h3B hB13)
    (cgLp17 cgL0 hB17) (cgLp19 hB19) (cgLp23 hB23) (cgLp31 hB31) (cgLp47 hB47) g hg hn hgr hc

/-- **H_Cgen′** (exact `MLoc/Inputs` form) from the remaining named hypotheses. -/
theorem H_Cgen'_final [Finite NativeSporadic.B]  (h3B : CgL3B) (h5B : CgL5B)
    (h27 : H_Cgen_27) (h54 : H_Cgen_54)
    (hB13 : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312)
    (hB17 : ∀ s : NativeSporadic.B, orderOf s = 17 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 68)
    (hB19 : ∀ s : NativeSporadic.B, orderOf s = 19 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 38)
    (hB23 : ∀ s : NativeSporadic.B, orderOf s = 23 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 46)
    (hB31 : ∀ s : NativeSporadic.B, orderOf s = 31 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 31)
    (hB47 : ∀ s : NativeSporadic.B, orderOf s = 47 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 47) :
    ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.Existence.tGmat} : Set Gmat),
      (∀ c : Gmat, c * g * c⁻¹ ∉ HmatG) → ¬ GoodRoot g →
      g * CFSG.Monster.Existence.tGmat ∈ commutatorSet Gmat → g ∈ commutatorSet Gmat :=
  H_Cgen'_of (cgenClassif_of_all h3B h5B hB13 hB17 hB19 hB23 hB31 hB47) h27 h54

end CFSG.LeanEval.Ore.M
