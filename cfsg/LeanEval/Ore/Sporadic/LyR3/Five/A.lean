module

public import LeanEval.Ore.Sporadic.LyR3.Five.AMain
public import LeanEval.Ore.Sporadic.LyR3.Five.RhoMain
public import LeanEval.Ore.Sporadic.LyR3.Five.FivePow
public import LeanEval.Ore.Sporadic.LyR3.Five.B

/-!
# Ly, stage 5A: `Stage 5 x`
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native
  CFSG.LeanEval.Ore.LyR3.AB

theorem order_xJ : orderOf lyFiveXJ = 5 := by
  refine orderOf_eq_prime lyFiveXJ_pow5 ?_
  intro h
  have h1 : Nat.card (Subgroup.centralizer ({lyFiveXJ} : Set J)) = Nat.card J := by
    rw [h]; simp [Subgroup.centralizer_eq_top_iff_subset]
  rw [lyFive_card_x, card_J'_five] at h1
  norm_num at h1

theorem stage5A_core : ∀ g ∈ Subgroup.centralizer ({lyFiveXJ} : Set J), lyFiveXJ ∈ Subgroup.zpowers g →
    Odd (orderOf g) → (∀ q, q.Prime → 5 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  refine stage_five_A_of_data lyFiveXJ p1 p2 order_xJ lyFive_card_x p1_mem p2_mem
    p1_pow3 p2_pow3 p12_commJ card_P3 x_orders.1 x_orders.2 ?_ ?_ hw_all
  · intro g _ hg _
    exact five_pow_comm g ⟨2, by rw [hg]; norm_num⟩
  · intro i h1 h4
    apply five_pow_comm
    refine ⟨1, ?_⟩
    have hd : orderOf (lyFiveXJ ^ i) ∣ 5 := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, mul_comm, pow_mul, lyFiveXJ_pow5, one_pow]
    rcases (Nat.dvd_prime Nat.prime_five).1 hd with h | h
    · exfalso
      have : lyFiveXJ ^ i = 1 := orderOf_eq_one_iff.1 h
      have := orderOf_dvd_of_pow_eq_one this
      rw [order_xJ] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · rw [h]; norm_num

end CFSG.LeanEval.Ore.LyR3
