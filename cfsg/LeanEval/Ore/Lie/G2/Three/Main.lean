module

public import LeanEval.Ore.Lie.G2.Three.CheckFix
public import LeanEval.Ore.Lie.G2.Three.CheckPts
public import LeanEval.Ore.Lie.G2.Three.CheckOne
public import LeanEval.Ore.Lie.G2.Three.CheckCard
public import LeanEval.Ore.Lie.G2.Three.CheckTs
public import LeanEval.Ore.Lie.G2.Three.CheckProf
public import LeanEval.Ore.Lie.G2.Three.CheckSum
public import LeanEval.Ore.Lie.G2.Three.CheckRep
public import LeanEval.Ore.Lie.G2.Three.CheckLab0
public import LeanEval.Ore.Lie.G2.Three.CheckLab1
public import LeanEval.Ore.Lie.G2.Three.CheckLab2
public import LeanEval.Ore.Lie.G2.Three.CheckLab3
public import LeanEval.Ore.Lie.G2.Three.CheckC0
public import LeanEval.Ore.Lie.G2.Three.CheckC1
public import LeanEval.Ore.Lie.G2.Three.CheckC2
public import LeanEval.Ore.Lie.G2.Three.CheckC3
public import LeanEval.Ore.Lie.G2.Three.CheckC4
public import LeanEval.Ore.Lie.G2.Three.CheckC5
public import LeanEval.Ore.Lie.G2.Three.CheckC6
public import LeanEval.Ore.Lie.G2.Three.CheckC7
public import LeanEval.Ore.Lie.G2.Three.CheckC8
public import LeanEval.Ore.Lie.G2.Three.CheckC9
public import LeanEval.Ore.Lie.G2.Three.CheckC10
public import LeanEval.Ore.Lie.G2.Three.CheckC11
public import LeanEval.Ore.Lie.G2.Three.CheckP0
public import LeanEval.Ore.Lie.G2.Three.CheckP1
public import LeanEval.Ore.Lie.G2.Three.CheckP2
public import LeanEval.Ore.Lie.G2.Three.CheckP3
public import LeanEval.Ore.Lie.G2.Three.CheckP4
public import LeanEval.Ore.Lie.G2.Three.CheckP5
public import LeanEval.Ore.Lie.G2.Three.CheckP6
public import LeanEval.Ore.Lie.G2.Three.CheckP7
public import LeanEval.Ore.Lie.G2.Three.CheckP8
public import LeanEval.Ore.Lie.G2.Three.CheckP9
public import LeanEval.Ore.Lie.G2.Three.CheckP10
public import LeanEval.Ore.Lie.G2.Three.CheckP11
public import LeanEval.Ore.Lie.G2.Three.CheckP12
public import LeanEval.Ore.Lie.G2.Three.CheckP13
public import LeanEval.Ore.Lie.G2.Three.CheckP14
public import LeanEval.Ore.Lie.G2.Three.CheckP15
public import LeanEval.Ore.Lie.G2.Three.CheckP16
public import LeanEval.Ore.Lie.G2.Three.CheckP17
public import LeanEval.Ore.Lie.G2.Three.CheckP18
public import LeanEval.Ore.Lie.G2.Three.CheckP19
public import LeanEval.Ore.Lie.G2.Three.CheckP20
public import CFSG.Adapters.TauCetiExceptional.BridgeG2
public import CFSG.Adapters.TauCetiExceptional.EvenBridgeG2
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
public import LeanEval.Ore.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# G2(3): Ore's conjecture for the carrier
-/

public section

namespace CFSG.LeanEval.Ore.G2S

open CFSG.RankThree.PartTwo.Census.Carrier.G2Three TauCeti CFSG.LeanEval.Ore.Sporadic

theorem labInv_all : ∀ k < 4, labInvOK k = true := by
  intro k hk
  interval_cases k
  exacts [labInvOK_0, labInvOK_1, labInvOK_2, labInvOK_3]

theorem classOK_all : ∀ k < 22, classOK k = true := by
  intro k hk
  interval_cases k
  · exact classOK_0
  · exact classOK_1
  · exact classOK_2
  · exact classOK_3
  · exact classOK_4
  · exact classOK_5
  · exact classOK_6
  · exact classOK_7
  · exact classOK_8
  · exact classOK_9
  · exact classOK_10
  · exact classOK_11
  · exact classOK_12
  · exact classOK_13
  · exact classOK_14
  · exact classOK_15
  · exact classOK_16
  · exact classOK_17
  · exact classOK_18
  · exact classOK_19
  · exact classOK_20
  · exact classOK_21

theorem row_of {j : ℕ} (h : (List.range 22).all (fun k => !decide (j < k) || pairOK j k) = true)
    {k : ℕ} (hk : k < 22) (hjk : j < k) : pairOK j k = true := by
  have := (List.all_eq_true.1 h) k (List.mem_range.2 hk)
  simpa [hjk] using this

theorem pairOK_all : ∀ j k, j < 22 → k < 22 → j < k → pairOK j k = true := by
  intro j k hj hk hjk
  have hj' : j < 21 := by omega
  interval_cases j
  · exact row_of pairRow_0 hk hjk
  · exact row_of pairRow_1 hk hjk
  · exact row_of pairRow_2 hk hjk
  · exact row_of pairRow_3 hk hjk
  · exact row_of pairRow_4 hk hjk
  · exact row_of pairRow_5 hk hjk
  · exact row_of pairRow_6 hk hjk
  · exact row_of pairRow_7 hk hjk
  · exact row_of pairRow_8 hk hjk
  · exact row_of pairRow_9 hk hjk
  · exact row_of pairRow_10 hk hjk
  · exact row_of pairRow_11 hk hjk
  · exact row_of pairRow_12 hk hjk
  · exact row_of pairRow_13 hk hjk
  · exact row_of pairRow_14 hk hjk
  · exact row_of pairRow_15 hk hjk
  · exact row_of pairRow_16 hk hjk
  · exact row_of pairRow_17 hk hjk
  · exact row_of pairRow_18 hk hjk
  · exact row_of pairRow_19 hk hjk
  · exact row_of pairRow_20 hk hjk

/-- Ore's statement for the permutation group `Gp` of order `4245696`, with all certificate checks discharged. -/
theorem ore_Gp_final (hcard : Nat.card Gp = 4245696) [Finite Gp] : commutatorSet Gp = Set.univ :=
  ore_Gp hcard labInv_all (tData fixOK_true ptsOK_true oneOK_true cardOK_true hcard)
    TsOK_true profOK_true repOK_all sumOK_true classOK_all pairOK_all

theorem finite_R3 : Finite R3 :=
  Nat.finite_of_card_ne_zero (by rw [card_R3]; norm_num)

theorem ρ_ne_one : ρ (gen4 0) ≠ 1 := by
  intro h
  have h1 : cd (ρ (gen4 0)) = CGk 0 := cd_ρ_gen_k 0
  rw [h, cd_one] at h1
  have h2 : CG.getD 0 0 ≠ idC := by decide +kernel
  apply h2
  unfold CGk at h1
  exact h1.symm

theorem ρ_injective [IsSimpleGroup R3] : Function.Injective ρ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with h | h
  · exact (injective_iff_map_eq_one ρ).2 fun g hg => by
      have : g ∈ ρ.ker := hg
      rw [h] at this
      simpa using this
  · exfalso
    apply ρ_ne_one
    have : gen4 0 ∈ ρ.ker := by rw [h]; trivial
    exact this

/-- Ore's conjecture for the simple group `R3` (the `G₂(3)` model): every element is a commutator. -/
theorem ore_R3_core [IsSimpleGroup R3] : commutatorSet R3 = Set.univ := by
  haveI := finite_R3
  have e : R3 ≃* Gp := MonoidHom.ofInjective ρ_injective
  have hcard : Nat.card Gp = 4245696 := by
    rw [← Nat.card_congr e.toEquiv]; exact card_R3
  haveI : Finite Gp := Finite.of_equiv R3 e.toEquiv
  exact commutatorSet_eq_univ_of_mulEquiv e (ore_Gp_final hcard)

end CFSG.LeanEval.Ore.G2S

namespace CFSG.LeanEval.Ore

open TauCeti CFSG.RankThree.PartTwo.Census.Carrier.G2Three CFSG.Blueprint CFSG.Blueprint.Chevalley

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000 in
/-- Ore for `G2(3)` on the carrier. -/
theorem g2_three_ore_core (q : TauCeti.PrimePower) (hv : (.G2 q : LieTypeIndex).Valid)
    (hq : q.card = 3) [Finite (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)]
    [IsSimpleGroup (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩)] :
    commutatorSet (ValidLieTypeIndex.Group ⟨.G2 q, hv⟩) = Set.univ := by
  have hp2 : q.p ≠ 2 := by
    intro hp
    have h1 := PrimePower.card_def q
    rw [hp, hq] at h1
    have : Even (2 ^ q.exponent) := (Nat.even_pow.2 ⟨even_two, q.exponent_pos.ne'⟩)
    rw [← h1] at this
    exact absurd this (by decide)
  have hK : Nat.card (ZMod 3) = q.card := by rw [Nat.card_zmod, hq]
  obtain ⟨b⟩ := CFSG.TauCetiBridge.untwistedBridge_G2 q hv hp2 (ZMod 3) hK
  let e : R3 ≃* ValidLieTypeIndex.Group ⟨.G2 q, hv⟩ :=
    CFSG.RankThree.PartTwo.Census.Carrier.G2Three.adjointQuotientEquivR3.symm.trans b
  haveI : IsSimpleGroup R3 := (MulEquiv.isSimpleGroup_congr e).2 inferInstance
  exact commutatorSet_eq_univ_of_mulEquiv e.symm G2S.ore_R3_core

end CFSG.LeanEval.Ore
