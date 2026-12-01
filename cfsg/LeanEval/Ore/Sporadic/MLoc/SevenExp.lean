module

public import LeanEval.Ore.Sporadic.MLoc.SevenExpData

public section

namespace CFSG.LeanEval.Ore.MLoc

open CFSG.KC.MonPcSeven

theorem phiOK_all : ∀ k < 7, phiOK (343 * k) 343 = true := by
  intro k hk
  interval_cases k <;> decide +kernel

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus
  (gq qR pcHyp_gq card_PSub_gq)
open CFSG.Monster.Generated (Gmat)

theorem finite_Gmat : Finite Gmat :=
  Nat.finite_of_card_ne_zero (by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [CFSG.Open.monsterOrder])

/-- Every element of the pc-presented subgroup `P = ⟨gq 0, …, gq 5⟩` has `g ^ 7 = 1`. -/
theorem pow_seven_of_mem_PSub [Finite Gmat] {g : Gmat}
    (hg : g ∈ CFSG.KC.BM.PcFive.PSub (gq 0) qR) : g ^ 7 = 1 := by
  obtain ⟨i, hi, rfl⟩ := mem_P_psi pcHyp_gq phiOK_all hg
  rw [pcHyp_gq.psi_pow phiOK_all (dec_red _), ord7_spec (ord7_all i hi), psi_zero]

/-- Piece 7S-8: every `7`-element of the Monster has order dividing `7`. -/
theorem orderOf_dvd_seven_of_sevenPower (g : Gmat) (hg : ∃ k, orderOf g = 7 ^ k) :
    orderOf g ∣ 7 := by
  haveI := finite_Gmat
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hcardG : Nat.card Gmat = 7 ^ 6 * (2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 *
      29 * 31 * 41 * 47 * 59 * 71) := by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]
    norm_num [CFSG.Open.monsterOrder]
  have hm7 : ¬ 7 ∣ (2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
      59 * 71) := by norm_num
  have hfac : (Nat.card Gmat).factorization 7 = 6 := by
    rw [hcardG]
    generalize (2 ^ 46 * 3 ^ 20 * 5 ^ 9 * 11 ^ 2 * 13 ^ 3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 *
      59 * 71) = m at hm7 ⊢
    have hm0 : m ≠ 0 := by rintro rfl; exact hm7 (dvd_zero 7)
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.Prime.factorization_pow (by norm_num), Nat.factorization_eq_zero_of_not_dvd hm7]
    simp
  let Sy : Sylow 7 Gmat := Sylow.ofCard (CFSG.KC.BM.PcFive.PSub (gq 0) qR)
    (by rw [hfac, card_PSub_gq])
  obtain ⟨k, hk⟩ := hg
  have hspow : IsPGroup 7 (Subgroup.zpowers g) := by
    refine IsPGroup.of_card (n := k) ?_
    rw [Nat.card_zpowers, hk]
  obtain ⟨Q, hQ⟩ := hspow.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq Gmat Sy Q
  have hgQ : g ∈ (Q : Subgroup Gmat) := hQ (Subgroup.mem_zpowers g)
  rw [← hx, Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists] at hgQ
  obtain ⟨t, ht, e⟩ := hgQ
  have ht7 : t ^ 7 = 1 := pow_seven_of_mem_PSub ht
  apply orderOf_dvd_of_pow_eq_one
  have : g = x * t * x⁻¹ := by rw [← e]; simp [MulAut.conj_apply]
  rw [this, show x * t * x⁻¹ = MulAut.conj x t by simp [MulAut.conj_apply], ← map_pow, ht7, map_one]

end CFSG.LeanEval.Ore.MLoc
