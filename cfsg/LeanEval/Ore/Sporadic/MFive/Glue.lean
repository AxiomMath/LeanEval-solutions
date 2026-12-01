module

public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK
public import CFSG.Certificates.Kernel.MonsterPcFive.Bridge
public import CFSG.Certificates.Kernel.MonsterPcFive.Center
public import Certificates.Kernel.MonsterPcFive.Tab
public import LeanEval.Ore.Sporadic.MFive.Surj
public import LeanEval.Ore.Sporadic.MFive.FFAll
public import LeanEval.Ore.Sporadic.MFive.Cover

/-!
# Every 5-element of the Monster is a commutator

Glues the pc model of the Sylow 5-subgroup of `Gmat` (`fiveGenG`, `PcHyp`) to `pcomm_surj`:
conjugation by the normaliser word `gw fiveNW[2]!` acts as `autW 2` on the generators
(`vecV_img`, `psi_gen`), which has no non-zero fixed point (`ff_all`), so `sylow5_comm`: every
element of `P` is `[n, z]`.  By Sylow (`isPGroup_mem_commutatorSet`) this gives `M_five_elements`:
every element of 5-power order of the Monster is a commutator.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.MFive

open CFSG.KC.MonPcFive CFSG.KC.MonPcFiveD CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFive
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterFiveCensus
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  _root_.Timmesfeld.PcFive _root_.Timmesfeld.PcReg
  CFSG.Monster.Existence CFSG.Monster.Generated CFSG.AGLEmbedding.Norton.MON5_7

/-- The normaliser word sends the pc generators to the images recorded in `fiveNImg` (kernel check). -/
theorem vecV_img : ∀ i < 9, (vecV (fiveNImg[2]!)[i]!).beq (dec (nthN (autW 2) i)) = true := by
  decide +kernel

/-- The pc map `psi` sends the basis vector `genV i` to the `i`-th generator of `P`. -/
theorem psi_gen (H : PcHyp (fiveGenG 0) (fiveGenG 1) (bG fiveGenG) (fiveGenG 8)) :
    ∀ i (hi : i < 9), psi (fiveGenG 0) (fiveGenG 1) (bG fiveGenG) (fiveGenG 8) (genV i) =
      fiveGenG ⟨i, hi⟩ := by
  intro i hi
  interval_cases i
  · exact psi_genV0
  · exact psi_genV1
  · exact psi_genVb (b := bG fiveGenG) ⟨0, by omega⟩
  · exact psi_genVb (b := bG fiveGenG) ⟨1, by omega⟩
  · exact psi_genVb (b := bG fiveGenG) ⟨2, by omega⟩
  · exact psi_genVb (b := bG fiveGenG) ⟨3, by omega⟩
  · exact psi_genVb (b := bG fiveGenG) ⟨4, by omega⟩
  · exact psi_genVb (b := bG fiveGenG) ⟨5, by omega⟩
  · exact psi_genV8

/-- Every element of the corpus Sylow 5-subgroup `P` of `Gmat` is `[n, z]`, `z ∈ P`. -/
theorem sylow5_comm : ∀ y ∈ Subgroup.closure (Set.range fiveGenG),
    y ∈ commutatorSet Gmat := by
  obtain ⟨hfin, hcard, hm, hpow, hcomm, hz⟩ := gmat_five_setup
  have H := pcHyp_of_rel hpow hcomm
  have C : TabChecks := ⟨tabT, tauT⟩
  rw [closure_range_eq H]
  intro y hy
  have hc : ∀ i < 9, gw fiveNW[2]! * psi (fiveGenG 0) (fiveGenG 1) (bG fiveGenG) (fiveGenG 8)
      (genV i) * (gw fiveNW[2]!)⁻¹ = psi (fiveGenG 0) (fiveGenG 1) (bG fiveGenG) (fiveGenG 8)
      (dec (nthN (autW 2) i)) := by
    intro i hi
    rw [psi_gen H i hi, ← V9.beq_eq (vecV_img i hi), ← prodAsc_eq_psi, ← lift_wordF_eq]
    exact fiveNorm_holds 2 (by norm_num) i hi
  obtain ⟨z, -, hz⟩ := pcomm_surj H C sigT hz hc ff_all y hy
  exact mem_commutatorSet_iff.2 ⟨gw fiveNW[2]!, z, by rw [← hz]; simp [commutatorElement_def]⟩

/-- Every element of 5-power order of the Monster group `Gmat` is a commutator. -/
theorem M_five_elements (g : Gmat) (hg : ∃ k : ℕ, orderOf g = 5 ^ k) : g ∈ commutatorSet Gmat := by
  obtain ⟨hfin, hcard, hm, hpow, hcomm, hz⟩ := gmat_five_setup
  have H := pcHyp_of_rel hpow hcomm
  have C : TabChecks := ⟨tabT, tauT⟩
  obtain ⟨k, hk⟩ := hg
  have hP : Nat.card (Subgroup.closure (Set.range fiveGenG)) = 5 ^ 9 := by
    rw [closure_range_eq H]
    exact card_P H C sigT hz
  have hpg : IsPGroup 5 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  exact isPGroup_mem_commutatorSet (by norm_num) _ hP hcard hm sylow5_comm hpg

end CFSG.LeanEval.Ore.MFive
