module

public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.KerQ.Inst2
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal
public import LeanEval.Ore.Sporadic.M3B.Syl.HcFinal2
public import LeanEval.Ore.Sporadic.M3B.Cw.CwHolds
public import LeanEval.Ore.Sporadic.M3B.Conj2A
public import LeanEval.Ore.Sporadic.M3B.P16.Final3
public import LeanEval.Ore.Sporadic.M3B.Step11N

/-!
# M-3B: `MainIn bridge_holds` from the genuinely missing leaves

`mainIn_of` discharges `hcard`, `hcls`, `hFz`, `hFw`, `h5` and `hker` (up to its two leaves),
`h11` (up to its two leaves).  The remaining hypotheses:

* `hlift`, `hP13` (the inputs of `KerQ.ker_rhoH0`),
* `hHx_ge`, `hrat` (the inputs of `h11_of'`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

theorem coe_rho_wH0 (hB : Bridge) :
    (rhoH0 ⟨wH0, wH0_mem hB⟩ : Matrix (Fin 12) (Fin 12) (ZMod 3)) = wMat := by
  have h := rhoH0_apply (⟨wH0, wH0_mem hB⟩ : H0) (wH0_mem hB).1
  rw [h, coe_rhoL]
  exact actMat_wH0 hB

theorem coe_rho_uH0 (hB : Bridge) :
    (rhoH0 ⟨uH0, uH0_mem hB⟩ : Matrix (Fin 12) (Fin 12) (ZMod 3)) = -wMat := by
  have h := rhoH0_apply (⟨uH0, uH0_mem hB⟩ : H0) (uH0_mem hB).1
  rw [h, coe_rhoL]
  exact actMat_uH0 hB

/-- **`MainIn bridge_holds`** from the four remaining leaves. -/
theorem mainIn_of
    (hlift : ∀ g ∈ rhoH0.range, ∃ c : H0, c * (⟨zH0, zH0_mem bridge_holds⟩ : H0) =
      (⟨zH0, zH0_mem bridge_holds⟩ : H0) * c ∧ rhoH0 c = g)
    (hP13 : Nat.card ↥(Subgroup.centralizer
      ({(⟨zH0, zH0_mem bridge_holds⟩ : H0)} : Set H0)) ≤ 3 * Nat.card rhoH0.range)
    (hHx_ge : ∀ x ∈ H0, orderOf x = 11 → 11 * 54 ≤ Nat.card ↥(H0 ⊓ Subgroup.centralizer {x}))
    (hrat : ∀ x ∈ H0, orderOf x = 11 → ∀ k : ℤ, ¬ (11 : ℤ) ∣ k →
      ∃ h ∈ H0, h * x * h⁻¹ = x ^ k) :
    MainIn bridge_holds := by
  have hB := bridge_holds
  have hcard := card_rhoH0_range
  have hker := KerQ.ker_rhoH0 hB hcard hlift hP13
  have hcls := hcls_of _ (coe_rho_wH0 hB)
  have I : Cls hB := ⟨hker, hcard, hcls, hcls8_of _ (coe_rho_uH0 hB), h2A_uH0⟩
  exact ⟨hker, hcard, hcls, hFz_of hB I, hFw_of hB I (hCw_holds hB),
    p16_h5_closed hB h2A_uH0 hker, h11_of' hker hcard hHx_ge hrat⟩

end CFSG.LeanEval.Ore.M3B
