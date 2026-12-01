module

public import LeanEval.Ore.Sporadic.B3B.NineSyl2
public import LeanEval.Ore.Sporadic.B3B.NineOrb0
public import LeanEval.Ore.Sporadic.B3B.NineOrb1
public import LeanEval.Ore.Sporadic.B3B.NineOrb2
public import LeanEval.Ore.Sporadic.B3B.NineOrb3
public import LeanEval.Ore.Sporadic.B3B.NineQ0
public import LeanEval.Ore.Sporadic.B3B.NineQ2
public import LeanEval.Ore.Sporadic.B3B.NineQ3

/-!
# 9-layer: Sylow 2-subgroups of the centralizers (instances)
-/

public section
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.B3B

theorem syl2_rep0 (hS : Nat.card S = 3317760) :
    ∀ B : S, B * rep0 = rep0 * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * rep0 = rep0 * c ∧ c * B * c⁻¹ ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} := by
  have hc := card_S_rep0
  rw [hS] at hc
  have hC : Nat.card (Subgroup.centralizer ({rep0} : Set S)) = 2 ^ 4 * 3 ^ 4 := by
    simp only [orbN0] at hc; omega
  refine syl2_generic rep0 _ 4 4 hC ?_ ?_
  · exact closure_le_centralizer rep0_rep gpQ0_all (by decide +kernel)
  · have := (Q0_card).1
    simp only [NQ0] at this
    rw [this]; norm_num

theorem syl2_rep1 (hS : Nat.card S = 3317760) :
    ∀ B : S, B * rep1 = rep1 * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * rep1 = rep1 * c ∧ c * B * c⁻¹ ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ0, p.2 = g} := by
  have hc := card_S_rep1
  rw [hS] at hc
  have hC : Nat.card (Subgroup.centralizer ({rep1} : Set S)) = 2 ^ 4 * 3 ^ 4 := by
    simp only [orbN1] at hc; omega
  refine syl2_generic rep1 _ 4 4 hC ?_ ?_
  · exact closure_le_centralizer rep1_rep gpQ0_all (by decide +kernel)
  · have := (Q0_card).1
    simp only [NQ0] at this
    rw [this]; norm_num

theorem syl2_rep2 (hS : Nat.card S = 3317760) :
    ∀ B : S, B * rep2 = rep2 * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * rep2 = rep2 * c ∧ c * B * c⁻¹ ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ2, p.2 = g} := by
  have hc := card_S_rep2
  rw [hS] at hc
  have hC : Nat.card (Subgroup.centralizer ({rep2} : Set S)) = 2 ^ 7 * 3 ^ 3 := by
    simp only [orbN2] at hc; omega
  refine syl2_generic rep2 _ 7 3 hC ?_ ?_
  · exact closure_le_centralizer rep2_rep gpQ2_all (by decide +kernel)
  · have := (Q2_card).1
    simp only [NQ2] at this
    rw [this]; norm_num

theorem syl2_rep3 (hS : Nat.card S = 3317760) :
    ∀ B : S, B * rep3 = rep3 * B → Nat.Coprime (orderOf B) 3 →
      ∃ c : S, c * rep3 = rep3 * c ∧ c * B * c⁻¹ ∈ Subgroup.closure {g : S | ∃ p ∈ gpQ3, p.2 = g} := by
  have hc := card_S_rep3
  rw [hS] at hc
  have hC : Nat.card (Subgroup.centralizer ({rep3} : Set S)) = 2 ^ 4 * 3 ^ 3 := by
    simp only [orbN3] at hc; omega
  refine syl2_generic rep3 _ 4 3 hC ?_ ?_
  · exact closure_le_centralizer rep3_rep gpQ3_all (by decide +kernel)
  · have := (Q3_card).1
    simp only [NQ3] at this
    rw [this]; norm_num

end CFSG.LeanEval.Ore.B3B
