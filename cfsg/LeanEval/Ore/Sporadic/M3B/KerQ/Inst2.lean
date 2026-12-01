module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Inst1
public import LeanEval.Ore.Sporadic.M3B.KerQ.Main2
public import LeanEval.Ore.Sporadic.M3B.MainFinal
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterThreeBCensus

/-!
# P11: `ker ρ = Q` on `H0`

`ker_rhoH0`: from `E_trivial` (the Hall 3'-subgroup of `ker ρ` is trivial), `KerCtx` for `H0`
(`ctxH0`), `hNormal3` and the P9 order `|ρ(H0)| = 2|Suz|`.  Leaves: `hlift` (the elements of `ρ(H0)`
lift to `C_{H0}(z)`; a few kd identities) and `hP13` (P13: `|C_{H0}(z)| ≤ 3|ρ(H0)|`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B.KerQ

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
/-- **P11.** `ker ρ = Q` on `H0`. -/
theorem ker_rhoH0 (hB : Bridge) (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (hlift : ∀ g ∈ rhoH0.range, ∃ c : H0, c * (⟨zH0, zH0_mem hB⟩ : H0) =
      (⟨zH0, zH0_mem hB⟩ : H0) * c ∧ rhoH0 c = g)
    (hP13 : Nat.card ↥(Subgroup.centralizer ({(⟨zH0, zH0_mem hB⟩ : H0)} : Set H0)) ≤
      3 * Nat.card rhoH0.range) :
    rhoH0.ker = QQ.subgroupOf H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set z : H0 := ⟨zH0, zH0_mem hB⟩ with hzdef
  have hz2 : z * z = 1 := Subtype.ext (by show zH0 * zH0 = 1; exact zH0_sq)
  have hRne : Nat.card rhoH0.range ≠ 0 := Nat.card_pos.ne'
  have hKne : Nat.card rhoH0.ker ≠ 0 := Nat.card_pos.ne'
  have hmul := Subgroup.card_ker_mul_card_range rhoH0
  -- `3`-part of `ker ρ`
  have hFac : (Nat.card ctxH0.K).factorization 3 = ctxH0.a := by
    show (Nat.card rhoH0.ker).factorization 3 = 13
    have hR7 : (Nat.card rhoH0.range).factorization 3 = 7 := by
      rw [hcard]; exact N3.factorization_three
    have hdvdM : Nat.card H0 ∣ Nat.card Gmat := Subgroup.card_subgroup_dvd_card H0
    have hle : (Nat.card H0).factorization 3 ≤ 20 := by
      have := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2 hdvdM 3
      rwa [factorization_Gmat] at this
    rw [← hmul, Nat.factorization_mul hKne hRne, Finsupp.add_apply, hR7] at hle
    have hge : 13 ≤ (Nat.card rhoH0.ker).factorization 3 := by
      have hd : 3 ^ 13 ∣ Nat.card rhoH0.ker := by
        have := Subgroup.card_dvd_of_le Q_le_ker
        rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe QQ_le_H0).toEquiv, card_QQ] at this
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hKne).1 hd
    omega
  obtain ⟨E, hEK, hEn, hE, hdis, hdec, hcardK⟩ := ctxH0.exists_hall hFac
  have hz3 : (rhoH0 z : GL (Fin 12) (ZMod 3)) = -1 := rhoH0_zH0_neg hB
  let m1 : rhoH0.range := ⟨rhoH0 z, ⟨z, rfl⟩⟩
  have hgens := gen_mem_range
  have hN3 : ∀ N : Subgroup rhoH0.range, N.Normal → m1 ∉ N → ¬ 3 ∣ Nat.card N := by
    intro N hN hm1
    refine N3.hNormal3 rhoH0.range (hgens _ (by simp)) (hgens _ (by simp)) (hgens _ (by simp))
      hcard N ?_
    intro n hn hneg
    apply hm1
    have : n = m1 := Subtype.ext (by rw [hneg]; exact hz3.symm)
    rw [← this]; exact hn
  have hRcard : 3 ^ 7 ∣ Nat.card rhoH0.range := by rw [hcard]; norm_num
  have hEdiv : Nat.card E ∣ N0 := by
    have hKQ : Nat.card rhoH0.ker = 3 ^ 13 * Nat.card E := by
      have := hcardK
      rw [show Nat.card ctxH0.Q = 3 ^ 13 from ctxH0.hQcard.trans (by norm_num [ctxH0])] at this
      exact this
    have hH0 : Nat.card H0 = Nat.card E * (3 ^ 13 * 2 * suzOrd) := by
      rw [← hmul, hKQ, hcard]; norm_num [suzOrd]; ring
    have hdvdM : Nat.card H0 ∣ CFSG.Open.monsterOrder := by
      rw [← CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
      exact Subgroup.card_subgroup_dvd_card H0
    have e : CFSG.Open.monsterOrder = N0 * (3 ^ 13 * 2 * suzOrd) := by
      show _ = KerQ.N0 * _
      norm_num [CFSG.Open.monsterOrder, suzOrd, KerQ.N0]
    rw [hH0, e] at hdvdM
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num [suzOrd]) hdvdM
  have hZnt : ∃ z0 ∈ ctxH0.Z, z0 ≠ 1 := by
    refine ⟨⟨tbw, QQ_le_H0 tbw_mem⟩, Subgroup.mem_subgroupOf.mpr (Subgroup.mem_zpowers tbw), ?_⟩
    intro h1
    have : tbw = 1 := congrArg Subtype.val h1
    have := tbCommData.orderOf_z
    rw [‹tbw = 1›, orderOf_one] at this
    omega
  have htriv := E_trivial ctxH0 rhoH0 rfl E hEK hE hdec z hz2 hlift hP13 hZnt m1 rfl hN3 hRcard
    hEdiv
  refine le_antisymm (fun k hk => ?_) Q_le_ker
  obtain ⟨q, hq, e, he, rfl⟩ := hdec k hk
  rw [htriv e he, mul_one]; exact hq

end CFSG.LeanEval.Ore.M3B.KerQ
