module

public import LeanEval.Ore.Sporadic.M3B.Step5M
public import LeanEval.Ore.Sporadic.M3B.Core
public import LeanEval.Ore.Sporadic.M3B.P16.H5M

/-!
# M3B P16: `5 ∣ [C(tbw) : H0] - 1` from the leaf hypotheses

Assembles `step5` with `K = KH ≃* HN` (`hdec_KH`, `hdat_KH`), `hrat_H0`, `hH5_H0`.
Named hypotheses: `hB` (Bridge), `h2A` (`uH0` is 2A), `hker : ker ρ = Q`, `hHa` (part (3)), and `H1`
(`hcls5`, R-level class data; 1ecb2b24).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.Open CFSG.Monster.Existence

theorem not_five_dvd_ker (hker : rhoH0.ker = QQ.subgroupOf H0) :
    ¬ 5 ∣ Nat.card rhoH0.ker := by
  have hk : Nat.card rhoH0.ker = 3 ^ 13 := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ]
  rw [hk]; norm_num

theorem p16_h5 (hB : Bridge)
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hHa : Nat.card ↥(H0 ⊓ Subgroup.centralizer ({aH0} : Set Gmat)) = 5 * 29160)
    (H1 : ∀ z ∈ rhoH0.range, orderOf z = 5 →
      (∃ h ∈ rhoH0.range, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = aR hB ^ k) ∨
        16 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({z} : Set (GL (Fin 12) (ZMod 3))))) :
    5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 := by
  haveI := CFSG.Monster.Generated.finite_Gmat
  have hN := not_five_dvd_ker hker
  exact step5 (t := tbw) (a := aH0) (H := H0) (K := KH) (orderOf_aH0 hB) inf_le_right
    (aH0_mem hB) (aH0_not_mem_KH hB) KH_le (hdec_KH hB h2A) (hdat_KH hB h2A) hHa
    (hrat_H0 hB hN) (fun z hz hz5 => hH5_H0 hB hN H1 z hz hz5)

end CFSG.LeanEval.Ore.M3B
