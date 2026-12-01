module

public import LeanEval.Ore.Sporadic.BFive.Conj27
public import LeanEval.Ore.Sporadic.MLoc.CgenDerive
public import LeanEval.Ore.Sporadic.MLoc.CgenRows
public import LeanEval.Ore.Sporadic.MLoc.G27.H27b
public import LeanEval.Ore.Sporadic.MWord.DihGlue
public import LeanEval.Ore.Sporadic.MWord.Dih54.Facts

/-!
# `H_Cgen_27` and `H_Cgen_54`

* `H_Cgen_27` is proved: every element of order 27 of `Gmat` is a commutator (`G27.h27b`).
* `H_Cgen_54` (54a = 27a · 2a, `|C_M| = 54`) is reduced, via `DihGlue.dih_single_cover` with
  `q = 27`, to three sorried inputs:
  - `Cgen54_pow`: the involution `g ^ 27` is `2A` (CTblLib: only 54a qualifies),
  - `Cgen54_words`: the word identities (dihedral certificate `b g b = g⁻¹`, `c b c⁻¹ = g b`,
    `g ^ 27 = tStar`) with `g` of order 54,
  - `Cgen54_cov`: all order-27 elements of `C(tGmat)` are `C(tGmat)`-conjugate to `g ^ 28`
    (`2.B` has a single class of order-27 elements, class 170 over B-27a).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- **H_Cgen_27**: all order-27 elements of the Monster model are commutators. -/
theorem H_Cgen_27_holds : H_Cgen_27 := fun g _ ho _ => G27.h27b g ho

/-- CTblLib: an element of order 54 of `C(2A)` with no `Hmat`-conjugate (class 54a) has `2A` 27th
power. -/
theorem Cgen54_pow : ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf g = 54 →
    NoHmatConj g → IsConj (g ^ 27) tGmat := fun _ _ ho hn =>
  pow_isConj_tGmat (q := 27) (by norm_num) (by rw [ho]) hn

/-- The word identities of the dihedral certificate for 54a (see `MWord/Dih50` for the template). -/
def Cgen54Words : Prop :=
  ∃ wB wG wC wGi : List Native.Gen,
    gw (wG ++ wGi) = gw [] ∧ gw (wB ++ wB) = gw [] ∧ gw (wB ++ wG ++ wB) = gw wGi ∧
    gw (wB ++ wC) = gw (wC ++ wB ++ wG) ∧ gw (List.replicate 27 wG).flatten = gw tStarW ∧
    gw (tStarW ++ tStarW) = gw [] ∧
    (∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 27 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = gw wG ^ 28)

/-- CTblLib: `2.B` has a single class of elements of order 27 (class 27a, mapping to the unique
class 27A of `B`), so any two order-27 elements of `C(tGmat)` are `C(tGmat)`-conjugate. -/
theorem cgen_order27_conj : ∀ y ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y = 27 →
    ∀ y' ∈ Subgroup.centralizer ({tGmat} : Set Gmat), orderOf y' = 27 →
      ∃ x ∈ Subgroup.centralizer ({tGmat} : Set Gmat), x * y * x⁻¹ = y' := by
  intro y hyc hy y' hyc' hy'
  obtain ⟨c, hc⟩ := CFSG.LeanEval.Ore.BM.cgen_order27_conj' (y := ⟨y, hyc⟩) (y' := ⟨y', hyc'⟩)
    (by rw [Subgroup.orderOf_mk]; exact hy) (by rw [Subgroup.orderOf_mk]; exact hy')
  exact ⟨c.1, c.2, congrArg Subtype.val hc⟩

set_option maxRecDepth 100000 in
/-- Certificate for 54a: the words and the covering statement for order-27 elements of `C(2A)`. -/
theorem Cgen54_words : Cgen54Words := by
  open CFSG.Applications.LeanEval.Ore.Sporadic.MWord.Dih54 in
  have E := Dih54_eq
  have g : ∀ {a b : List Native.Gen}, wordLin a = wordLin b → gw a = gw b := fun h => Subtype.ext h
  have h27 := g54_pow27
  have h54 := g54_order
  have hy0 : orderOf (g54 ^ 28) = 27 := by
    rw [orderOf_pow' _ (by norm_num), h54]; norm_num
  have hy0c : g54 ^ 28 ∈ Subgroup.centralizer ({tGmat} : Set Gmat) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← h27, ← pow_add, ← pow_add, add_comm]
  exact ⟨wB, wG, wC, wGi, g E.1, g E.2.1, g E.2.2.1, g E.2.2.2.1, g E.2.2.2.2.1, g E.2.2.2.2.2,
    fun y hy ho => cgen_order27_conj y hy ho _ hy0c hy0⟩

/-- **H_Cgen_54** from the certificate. -/
theorem H_Cgen_54_of (hw : Cgen54Words) (hp : ∀ g ∈ Subgroup.centralizer ({tGmat} : Set Gmat),
    orderOf g = 54 → NoHmatConj g → IsConj (g ^ 27) tGmat) : H_Cgen_54 := by
  intro g hg ho hn
  obtain ⟨wB, wG, wC, wGi, e0, e1, e2, e3, e4, e5, hcov⟩ := hw
  exact DihGlue.dih_single_cover (q := 27) (by norm_num) wB wG wC wGi e0 e1 e2 e3 e4 e5 hcov g
    (by rw [ho]) (hp g hg ho hn)

theorem H_Cgen_54_holds : H_Cgen_54 := H_Cgen_54_of Cgen54_words Cgen54_pow

end CFSG.LeanEval.Ore.M
