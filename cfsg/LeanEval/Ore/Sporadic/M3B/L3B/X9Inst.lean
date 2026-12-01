module

public import LeanEval.Ore.Sporadic.M3B.L3B.Final
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafDefs
public import LeanEval.Ore.Sporadic.M3B.L3B.ExclGlue
public import LeanEval.Ore.Sporadic.M3B.L3B.H3BKlein
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.Conj2A
public import LeanEval.Ore.Sporadic.MLoc.ExclSplit
public import LeanEval.Ore.Sporadic.MLoc.FiveBPrime.Eleven

/-!
# `X9` (ExclSplit) from `x9_excl`, with the genuinely missing inputs named

`x9_of I h5 h9 hJ : X9` where `I : MainIn bridge_holds` (the M-3B bundle, built by
`M3B/MainIn.mainIn_of` from its four leaves, tasks–) and the three remaining
statements `Hcls5`, `H9even`, `HJ13` (math: `C_M(3B) = 3^{1+12}.2Suz`, `H0 = C(tbw)`).
Also exports the helper facts (`hz2_bridge`, `h2B_of`, …) shared with `CgL3BInst`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- the real `H0`-elements `z'`, `w'` and `a'` of `M3B/Conj*` -/
noncomputable def zBr : H0 := ⟨zH0, zH0_mem bridge_holds⟩
/-- `wH0` as an element of `H0` -/
noncomputable def wBr : H0 := ⟨wH0, wH0_mem bridge_holds⟩
/-- `aH0` as an element of `H0` -/
noncomputable def aBr : H0 := ⟨aH0, (aH0_mem bridge_holds : aH0 ∈ H0)⟩

/-- **`hcls5`**: the order-5 elements of `ρ(H0) ≅ 2.Suz`-quotient are `mfix 0` or `mfix 4` and then
conjugate to `ρ(aH0)` (5A/5B of Suz; owner: see subtask). -/
def Hcls5 : Prop := ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
  (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aBr * h⁻¹)

/-- `zBr` maps to `-1` under `rhoH0`. -/
theorem hzρ_bridge : rhoH0 zBr = -1 := rhoH0_neg_one (actMat_zH0 bridge_holds)

/-- `zBr` is an involution. -/
theorem hz2_bridge : orderOf zBr = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext; show zH0 ^ 2 = 1; rw [pow_two]; exact zH0_sq
  · intro h1
    have := hzρ_bridge
    rw [h1, map_one] at this
    exact neg_one_ne_one_GL this.symm

/-- `wBr` is an involution. -/
theorem hw2_bridge : orderOf wBr = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext; show wH0 ^ 2 = 1; rw [pow_two]; exact wH0_sq
  · intro h1
    have h2 : wH0 = 1 := by
      have : (wBr : Gmat) = 1 := by rw [h1]; rfl
      exact this
    have := actMat_wH0 bridge_holds
    rw [h2, tbCommData.actMat_one] at this
    have h3 : (wMat : Matrix (Fin 12) (Fin 12) (ZMod 3)) ≠ 1 := by decide +kernel
    exact h3 this.symm

/-- `zBr` is a 2B involution (conjugate to `xGmat`). -/
theorem hzx_bridge : IsConj xGmat (zBr : Gmat) := isConj_iff.2 ⟨hzH0⁻¹, by
  show hzH0⁻¹ * xGmat * hzH0⁻¹⁻¹ = zH0
  rw [inv_inv]
  calc hzH0⁻¹ * xGmat * hzH0 = hzH0⁻¹ * (xGmat * hzH0) := by group
    _ = hzH0⁻¹ * (hzH0 * zH0) := by rw [zH0_conj]
    _ = zH0 := by group⟩

/-- `wBr` is a 2B involution (conjugate to `xGmat`). -/
theorem hwx_bridge : IsConj xGmat (wBr : Gmat) := isConj_iff.2 ⟨(gw hwN)⁻¹, by
  show (gw hwN)⁻¹ * xGmat * (gw hwN)⁻¹⁻¹ = wH0
  rw [inv_inv]
  calc (gw hwN)⁻¹ * xGmat * gw hwN = (gw hwN)⁻¹ * (xGmat * gw hwN) := by group
    _ = (gw hwN)⁻¹ * (gw hwN * wH0) := by rw [wH0_conj]
    _ = wH0 := by group⟩

/-- the 2B-class statement for involutions of `H0`, from the M-3B bundle -/
theorem h2B_of (I : MainIn bridge_holds) :
    ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat) :=
  twoB_of_mfix zBr wBr hz2_bridge hw2_bridge hzρ_bridge I.hker I.hcls hzx_bridge hwx_bridge

/-- `aBr` is a 5A element (conjugate to `t5A`). -/
theorem haA_bridge : IsConj t5A (aBr : Gmat) := by
  have hB := bridge_holds
  have h5A : Is5A aH0 := ⟨orderOf_aH0 hB, aH0_invertedByTwoA hB M3B.h2A_uH0⟩
  exact is5A_conj ⟨aH0, h5A⟩ h5A

/-- `aBr` has order `5`. -/
theorem haH_bridge : orderOf aBr = 5 :=
  (Subgroup.orderOf_mk (H := H0) aH0 (aH0_mem bridge_holds : aH0 ∈ H0)).trans
    (orderOf_aH0 bridge_holds)

/-- **`X9`** (of `MLoc/ExclSplit`) from the M-3B bundle and the three remaining statements. -/
theorem X9Inst.x9_of (I : MainIn bridge_holds) (h5 : Hcls5) (h9 : H9even) (hJ : HJ13) : X9 :=
  ExclGlue.x9_excl (ExclGlue.x3root_excl h3B_holds) I.eq I.hker I.hcard (h2B_of I) zBr hz2_bridge hzρ_bridge
    aBr haA_bridge haH_bridge h5 h9 hJ FiveBPrime.goodRoot_of_eleven_dvd

end CFSG.LeanEval.Ore.M
