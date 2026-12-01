module

public import LeanEval.Ore.Sporadic.MLoc.Defs
public import LeanEval.Ore.Sporadic.MLoc.Exist
public import LeanEval.Ore.Sporadic.MHmat.HHAll
public import LeanEval.Ore.Sporadic.MLoc.PurePrimes
public import LeanEval.Ore.Sporadic.MLoc.G27.H27b
public import LeanEval.Ore.Sporadic.MLoc.OreExports
public import LeanEval.Ore.Sporadic.MLoc.Split3C
public import LeanEval.Ore.Sporadic.MLoc.Split5A
public import LeanEval.Ore.Sporadic.MLoc.Local7A
public import LeanEval.Ore.Sporadic.MLoc.Local11
public import LeanEval.Ore.Sporadic.MLoc.CgenAsm
public import LeanEval.Ore.Sporadic.MLoc.Residual
public import LeanEval.Ore.Sporadic.MLoc.ExclAsm
public import LeanEval.Ore.Sporadic.MLoc.ResidualB
public import LeanEval.Ore.Sporadic.B.Primes.Chain

/-!
# `ore_sporadic_M`: the single list of named inputs

Every `sorry` in the `ore_sporadic_M` development lives in THIS file, one named theorem per piece
of `tasks/spor-M.md`. A piece is finished by proving its theorem in a new file (which imports
`MLoc.Defs` and whatever it needs) and replacing the `sorry` here by a reference to it, or by
moving the proof in. `MLoc.Assembly` derives `ore_sporadic_M` from these via the "involution
first" cover `commutatorSet_eq_univ_of_invol` (`MLoc.CoverInv`).

The three residual hypotheses `H_Cgen`, `H_Excl`, `H_27b` are the ones expected to stay in the final
report; each is stated minimally (exactly what the cover consumes).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated

/-! ## Feasible pieces -/

/-- H-Hmat. Every element of `Hmat = C(2B) = 2^{1+24}.Co1` is a commutator in `M`. -/
theorem M_hmat : ∀ g ∈ HmatG, g ∈ commutatorSet Gmat := Hmat.M_hmat

/-- existence of the classes 3A, 3C, 5A (so that the picked `t3A`, `t3C`, `t5A` are the real ones) -/
theorem M_ex3A : ∃ t, Is3A t := M_ex3A_proof
theorem M_ex3C : ∃ t, Is3C t := M_ex3C_proof
theorem M_ex5A : ∃ t, Is5A t := M_ex5A_proof

/-! H-3A is `M_local_3A'` (`MLoc/Inputs3A.lean`, NoInvol form; the cover is `CoverInv2`). -/
/-- H-split. Every element of `C(3C) = 3 × Th` is a commutator in `M`. -/
theorem M_local_3C : ∀ g ∈ Subgroup.centralizer ({t3C} : Set Gmat), g ∈ commutatorSet Gmat := by
  exact local_of_Is3C oreTh (pick_spec M_ex3C_proof)
/-- H-split. Every element of `C(5A) = 5 × HN` is a commutator in `M`. -/
theorem M_local_5A : ∀ g ∈ Subgroup.centralizer ({t5A} : Set Gmat), g ∈ commutatorSet Gmat := by
  exact local_of_Is5A oreHN (pick_spec M_ex5A_proof)
/-- H-split. Every element of `C(7A) = 7 × He` is a commutator in `M`. -/
theorem M_local_7A : ∀ g ∈ Subgroup.centralizer ({t7A} : Set Gmat), g ∈ commutatorSet Gmat := by
  exact local_of_7A oreHe
/-- H-split. Every element of `C(11A) = 11 × M12` is a commutator in `M`. -/
theorem M_local_11 : ∀ g ∈ Subgroup.centralizer ({t11} : Set Gmat), g ∈ commutatorSet Gmat := by
  exact M_local_11_proof

/-- H-pure. Every element of order 29 is a commutator (a single class 29a, `29 ∥ |M|`). -/
theorem M_pure_29 : ∀ g : Gmat, orderOf g = 29 → g ∈ commutatorSet Gmat :=
  pure_29
/-- H-pure. Every element of order 41 is a commutator. -/
theorem M_pure_41 : ∀ g : Gmat, orderOf g = 41 → g ∈ commutatorSet Gmat :=
  pure_41
/-- H-pure. Every element of order 59 is a commutator. -/
theorem M_pure_59 : ∀ g : Gmat, orderOf g = 59 → g ∈ commutatorSet Gmat :=
  pure_59
/-- H-pure. Every element of order 71 is a commutator. -/
theorem M_pure_71 : ∀ g : Gmat, orderOf g = 71 → g ∈ commutatorSet Gmat :=
  pure_71

/-! ## Residual hypotheses -/

/-- **H_Cgen.** Every element of `C(2A) = Cgen ≅ 2.B` is a commutator in `M`
(Ore's conjecture for the centraliser of a 2A-involution; B-scale). -/
theorem H_Cgen : ∀ g ∈ Subgroup.centralizer ({CFSG.Monster.Existence.tGmat} : Set Gmat),
    g ∈ commutatorSet Gmat :=
  H_Cgen_of_parts residual_good3A M_local_3C M_local_5A M_local_7A M_local_11
    residual_CgL3B residual_CgL5B residual_H_Cgen_27 residual_H_Cgen_54
    CFSG.LeanEval.Ore.B13_card_centralizer_le_all CFSG.LeanEval.Ore.B17_card_centralizer_le_all
    CFSG.LeanEval.Ore.B19_card_centralizer_le_all CFSG.LeanEval.Ore.B23_card_centralizer_le_all
    CFSG.LeanEval.Ore.B31_bound_all CFSG.LeanEval.Ore.B47_bound_all

/-- **H_Excl.** If no involution commutes with `g` (i.e. `|C(g)|` is odd), then either some
non-trivial power of `g` is conjugate to a representative of 3A, 3C, 5A, 7A or 11A, or `g` has
order 27, 29, 41, 59 or 71. (True in `M`: the odd-centraliser classes are 27b, 29a, 41a, 59ab,
71ab and classes with a root in 3A/3C/5A/7A/11A.) -/
theorem H_Excl : ∀ g : Gmat, NoInvol g →
    GoodRoot g ∨ orderOf g = 27 ∨ orderOf g = 29 ∨ orderOf g = 41 ∨ orderOf g = 59 ∨
      orderOf g = 71 :=
  H_Excl_of residual_ThreeBCore residual_X9 residual_X25 residual_HBigPair13

/-- **H_27b.** Every element of order 27 with odd-order centraliser is a commutator
(the single class 27b, a pure 3-element with `|C| = 243`). -/
theorem H_27b : ∀ g : Gmat, orderOf g = 27 → NoInvol g → g ∈ commutatorSet Gmat :=
  fun g hg _ => G27.h27b g hg

end CFSG.LeanEval.Ore.M
