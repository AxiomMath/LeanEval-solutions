module

public import LeanEval.Ore.Sporadic.M3B.H0
public import LeanEval.Ore.Sporadic.M3B.Divisors
public import CFSG.YGroups.Y443.Tri.Finiteness

/-!
# M-3B P18: `C_M(tbw) = H0 = Q.2Suz`

`centralizer_tbw_eq_H0`: given `|H0| = 3¹³·2·|Suz|` (P9 + P11) and the three congruences
`2⁹, 5, 11 ∣ [C : H0] - 1` (P15, P16, P17), the index `n = [C : H0]` divides
`N0 = |M| / |H0|` and is `≡ 1 mod 28160`, so `n = 1` (`no_divisor`, P7).
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated

/-- `|Suz|`. -/
abbrev suzOrd : ℕ := 448345497600

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000 in
theorem index_eq_one {n : ℕ} (hn : 1 ≤ n) (hdvd : n ∣ N0) (h2 : 2 ^ 9 ∣ n - 1) (h5 : 5 ∣ n - 1)
    (h11 : 11 ∣ n - 1) : n = 1 := by
  apply no_divisor n hdvd
  have h : 28160 ∣ n - 1 := by
    have c1 : Nat.Coprime (2 ^ 9) 5 := by norm_num
    have c2 : Nat.Coprime (2 ^ 9 * 5) 11 := by norm_num
    have := Nat.Coprime.mul_dvd_of_dvd_of_dvd c2 (Nat.Coprime.mul_dvd_of_dvd_of_dvd c1 h2 h5) h11
    simpa using this
  omega

/-- **P18.** -/
theorem centralizer_tbw_eq_H0 (hcard : Nat.card H0 = 3 ^ 13 * 2 * suzOrd)
    (h2 : 2 ^ 9 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h5 : 5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h11 : 11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1) :
    Subgroup.centralizer {tbw} = H0 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  set C := Subgroup.centralizer ({tbw} : Set Gmat)
  have hle : H0 ≤ C := inf_le_right
  have hmul : H0.relIndex C * Nat.card H0 = Nat.card C := by
    have := Subgroup.relIndex_mul_card H0 C
    rwa [inf_of_le_left hle] at this
  have hdvdM : Nat.card C ∣ CFSG.Open.monsterOrder := by
    rw [← CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]; exact Subgroup.card_subgroup_dvd_card C
  have hN : H0.relIndex C ∣ N0 := by
    rw [← hmul, hcard] at hdvdM
    have e : CFSG.Open.monsterOrder = N0 * (3 ^ 13 * 2 * suzOrd) := by
      rw [N0_eq]; norm_num [CFSG.Open.monsterOrder, suzOrd]
    rw [e] at hdvdM
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) hdvdM
  have hpos : 1 ≤ H0.relIndex C := by
    rcases Nat.eq_zero_or_pos (H0.relIndex C) with h | h
    · rw [h, zero_mul] at hmul
      exact absurd hmul.symm (Nat.card_pos.ne')
    · exact h
  have h1 := index_eq_one hpos hN h2 h5 h11
  exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hle

theorem card_centralizer_tbw (hcard : Nat.card H0 = 3 ^ 13 * 2 * suzOrd)
    (h2 : 2 ^ 9 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h5 : 5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h11 : 11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1) :
    Nat.card (Subgroup.centralizer {tbw}) = 3 ^ 13 * 2 * suzOrd := by
  rw [centralizer_tbw_eq_H0 hcard h2 h5 h11, hcard]

theorem centralizer_tbw_le_normalizer (hcard : Nat.card H0 = 3 ^ 13 * 2 * suzOrd)
    (h2 : 2 ^ 9 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h5 : 5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1)
    (h11 : 11 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1) :
    Subgroup.centralizer {tbw} ≤ Subgroup.normalizer (QQ : Set Gmat) := by
  rw [centralizer_tbw_eq_H0 hcard h2 h5 h11]
  intro b hb
  have hbL : b ∈ tbL := hb.1
  rw [Subgroup.mem_normalizer_iff'']
  intro g
  constructor
  · intro hg
    exact tbL_conj b hbL g hg
  · intro hg
    have := tbL_conj b⁻¹ (tbL.inv_mem hbL) _ hg
    simpa [mul_assoc] using this
