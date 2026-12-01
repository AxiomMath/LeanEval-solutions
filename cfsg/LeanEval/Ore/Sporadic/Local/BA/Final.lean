module

public import LeanEval.Ore.Sporadic.Local.BA.Inst2
public import LeanEval.Ore.Sporadic.Local.BA.Theta3
public import CFSG.Monster.B.Final.PinnedBOrder

/-!
# B-A1/A3: `XData (Carrier .B) 22 2` and the order of `B`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic

/-- the interface data for the Baby Monster -/
@[expose] noncomputable def xdataCarrierB :
    CFSG.LeanEval.Ore.Sporadic.Local.XCalc.XData (Carrier .B) 22 2 :=
  xdataB'

theorem xdataCarrierB_g : xdataCarrierB.g = gT := rfl
theorem xdataCarrierB_q : xdataCarrierB.q = qT := rfl
theorem xdataCarrierB_img : xdataCarrierB.img = iT := rfl
theorem xdataCarrierB_imgInv : xdataCarrierB.imgInv = iiT := rfl

theorem card_carrierB :
    Nat.card (Carrier .B) = 2 ^ 41 * 1889375872099856765625 := by
  show Nat.card NativeSporadic.B = _
  rw [CFSG.Monster.Existence.card_nativeB]; rfl

theorem two_pow_41_dvd_card_carrierB : 2 ^ 41 ∣ Nat.card (Carrier .B) :=
  ⟨_, card_carrierB⟩

theorem odd_cofactor_carrierB : Odd 1889375872099856765625 := by decide

theorem card_KB : Nat.card CFSG.Monster.B.KB = 354883595661213696000 :=
  (CFSG.Monster.B.pinned_B_max2_full_native_centralizer_and_two_part
    CFSG.Monster.B.CTIB.betaS_explicit ιB ιB_beta).2.1

theorem two_pow_41_dvd_card_KB : 2 ^ 41 ∣ Nat.card CFSG.Monster.B.KB := by
  rw [card_KB]; norm_num

/-- the quotient `KB → Co2` of the Baby Monster local subgroup `KB = 2^{1+22}.Co2` -/
@[expose] noncomputable def thetaCarrierB :
    CFSG.Monster.B.KB →* Carrier .Co2 := theta

/-- words in the Co2 seeds, evaluated in the native carrier -/
@[expose] noncomputable def evalWordCo2 (L : List ℕ) : Carrier .Co2 := evalWord L

theorem thetaCarrierB_surjective : Function.Surjective thetaCarrierB := theta_surjective

theorem thetaCarrierB_eq_one (h : CFSG.Monster.B.KB) :
    thetaCarrierB h = 1 ↔ h.1 ∈ xdataCarrierB.E := theta_eq_one h

theorem xdataCarrierB_gH_mem (k : Fin 2) : xdataCarrierB.gH k ∈ CFSG.Monster.B.KB := gH_mem k

theorem thetaCarrierB_gH (k : Fin 2) :
    thetaCarrierB ⟨xdataCarrierB.gH k, xdataCarrierB_gH_mem k⟩ = evalWordCo2 (wordCo2 k) :=
  theta_gH k

end CFSG.LeanEval.Ore.Sporadic.Local.BA
