module

public import LeanEval.Ore.Sporadic.M3B.Syl.HcLet
public import LeanEval.Ore.Sporadic.M3B.Syl.WordEq
public import LeanEval.Ore.Sporadic.M3B.Syl.Pc

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

@[expose] def rel1L : List (ℕ × ℕ × List ℕ) := [(0, 1, [2, 12, 14, 18, 20, 24, 26]), (0, 2, [8]), (0, 3, [4, 6, 8, 14, 16, 18, 20, 24]), (0, 4, [4, 18, 20]), (0, 5, [10, 16]), (0, 6, [14]), (0, 7, [12, 18, 20, 22, 24, 26]), (0, 8, [16, 18, 20, 26]), (0, 9, [18, 22, 24]), (0, 10, [18, 20, 22, 26]), (0, 11, [24]), (0, 12, [22]), (0, 13, [26]), (1, 2, [4, 6, 8, 14, 16, 24]), (1, 3, [8]), (1, 4, [6, 22, 24, 26]), (1, 5, [10, 12, 14]), (1, 6, [14, 16, 18, 24, 26]), (1, 7, [12, 16, 18, 20, 26]), (1, 8, [16, 22, 24]), (1, 9, [18, 22, 24]), (1, 10, [18, 20, 22, 26]), (1, 11, [24]), (1, 12, [22]), (1, 13, [26]), (2, 3, [6, 16, 18, 24]), (2, 4, [8, 12, 14, 22, 24, 26]), (2, 5, [10, 14, 16, 18, 22]), (2, 6, [12, 18, 24, 26]), (2, 7, [14]), (2, 8, [16, 18, 20, 22, 24, 26]), (2, 9, [22]), (2, 10, [18]), (2, 11, [20, 22, 24, 26]), (2, 12, [18, 22, 24]), (2, 13, [26]), (3, 4, [8, 12, 14, 16, 18, 20]), (3, 5, [10, 14, 20, 24, 26]), (3, 6, [12]), (3, 7, [14, 20, 22]), (3, 8, [16, 20, 22]), (3, 9, [22]), (3, 10, [18]), (3, 11, [20, 22, 24, 26]), (3, 12, [18, 22, 24]), (3, 13, [26]), (4, 5, [10, 12, 16, 26]), (4, 6, [12, 18, 24, 26]), (4, 7, [14, 18, 24, 26]), (4, 8, [16, 18, 24, 26]), (4, 9, [20]), (4, 10, [20, 22, 24, 26]), (4, 11, [18]), (4, 12, [18, 20, 24]), (4, 13, [26]), (5, 6, [12, 18, 24, 26]), (5, 7, [14]), (5, 8, [16, 18, 24, 26]), (5, 9, [18, 20, 24]), (5, 10, [24]), (5, 11, [18, 20, 22, 26]), (5, 12, [20]), (5, 13, [26]), (6, 7, [14, 18, 24, 26]), (6, 8, [16]), (6, 9, [20, 22, 24, 26]), (6, 10, [22]), (6, 11, [20]), (6, 12, [18, 20, 22, 26]), (6, 13, [26]), (7, 8, [16, 18, 24, 26]), (7, 9, [20, 22, 24, 26]), (7, 10, [22]), (7, 11, [20]), (7, 12, [18, 20, 22, 26]), (7, 13, [26]), (8, 9, [18]), (8, 10, [20]), (8, 11, [22]), (8, 12, [24]), (8, 13, [26]), (9, 10, [20]), (9, 11, [22]), (9, 12, [24]), (9, 13, [26]), (10, 11, [22]), (10, 12, [24]), (10, 13, [26]), (11, 12, [24]), (11, 13, [26]), (12, 13, [26])]

@[expose] def rel2L : List (ℕ × List ℕ) := [(0, [12, 14, 16, 20]), (1, [16, 24]), (2, [14, 16, 18, 22]), (3, [14, 18, 20]), (4, [12, 16, 18, 24]), (5, []), (6, [18, 24, 26]), (7, [18, 24, 26]), (8, [18, 24, 26]), (9, []), (10, []), (11, []), (12, []), (13, [])]

theorem rel1_ok : rel1L.all (fun r => wordEqG letMT invMT 14 [2 * r.1, 2 * r.2.1] (r.2.2 ++ [2 * r.1])) = true := by
  decide +kernel

theorem rel2_ok : rel2L.all (fun r => wordEqG letMT invMT 14 [2 * r.1, 2 * r.1] r.2) = true := by
  decide +kernel

theorem rel1_cover : ∀ k < 14, ∀ j < 14, k < j → ∃ r ∈ rel1L, r.1 = k ∧ r.2.1 = j := by
  decide +kernel

theorem rel2_cover : ∀ k < 14, ∃ r ∈ rel2L, r.1 = k := by decide +kernel

theorem rel1_supp : rel1L.all (fun r => r.2.2.all (fun c => decide (c % 2 = 0 ∧ r.1 + 1 ≤ c / 2 ∧ c / 2 < 14))) = true := by
  decide +kernel

theorem rel2_supp : rel2L.all (fun r => r.2.all (fun c => decide (c % 2 = 0 ∧ r.1 + 1 ≤ c / 2 ∧ c / 2 < 14))) = true := by
  decide +kernel

theorem hbT : ∀ c, c < 14 → ∀ _ : ℕ, True := fun _ _ _ => trivial

theorem evalW_mem_pcT (k : ℕ) : ∀ w : List ℕ, (∀ c ∈ w, c % 2 = 0 ∧ k ≤ c / 2 ∧ c / 2 < 14) →
    evalW gT w ∈ pcT gT 14 k
  | [], _ => by rw [evalW_nil]; exact Subgroup.one_mem _
  | c :: w, h => by
    rw [evalW_cons]
    have hc := h c (by simp)
    rw [if_pos hc.1]
    exact Subgroup.mul_mem _ (pcT_self_mem gT 14 k (c / 2) hc.2.1 hc.2.2)
      (evalW_mem_pcT k w fun c' hc' => h c' (by simp [hc']))

theorem gT_wordEq (w1 w2 : List ℕ) (h : wordEqG letMT invMT 14 w1 w2 = true) :
    evalW gT w1 = evalW gT w2 :=
  wordEqG_spec gT 14 letMT invMT (fun l hl => (hletT l hl).1) (fun l hl => (hletT l hl).2) w1 w2 h

theorem pc_h1 : ∀ k, k < 14 → ∀ j, k < j → j < 14 →
    gT k * gT j * (gT k)⁻¹ ∈ pcT gT 14 (k + 1) := by
  intro k hk j hkj hj
  obtain ⟨r, hr, hr1, hr2⟩ := rel1_cover k hk j hj hkj
  have h1 := List.all_eq_true.1 rel1_ok r hr
  have h2 := List.all_eq_true.1 rel1_supp r hr
  have e := gT_wordEq _ _ h1
  rw [evalW_cons, evalW_cons, evalW_nil, evalW_append, evalW_cons, evalW_nil, hr1, hr2] at e
  have e1 : ∀ i : ℕ, 2 * i % 2 = 0 := fun i => Nat.mul_mod_right 2 i
  have e2 : ∀ i : ℕ, 2 * i / 2 = i := fun i => Nat.mul_div_cancel_left i (by norm_num)
  simp only [e1, e2, if_true, mul_one] at e
  have hmem : evalW gT r.2.2 ∈ pcT gT 14 (k + 1) := by
    refine evalW_mem_pcT (k + 1) _ fun c hc => ?_
    have := List.all_eq_true.1 h2 c hc
    simp only [decide_eq_true_eq] at this
    rw [hr1] at this
    exact this
  have : gT k * gT j * (gT k)⁻¹ = evalW gT r.2.2 := by
    rw [e]; group
  rw [this]; exact hmem

theorem pc_h2 : ∀ k, k < 14 → gT k ^ 2 ∈ pcT gT 14 (k + 1) := by
  intro k hk
  obtain ⟨r, hr, hr1⟩ := rel2_cover k hk
  have h1 := List.all_eq_true.1 rel2_ok r hr
  have h2 := List.all_eq_true.1 rel2_supp r hr
  have e := gT_wordEq _ _ h1
  rw [evalW_cons, evalW_cons, evalW_nil, hr1] at e
  have e1 : ∀ i : ℕ, 2 * i % 2 = 0 := fun i => Nat.mul_mod_right 2 i
  have e2 : ∀ i : ℕ, 2 * i / 2 = i := fun i => Nat.mul_div_cancel_left i (by norm_num)
  simp only [e1, e2, if_true, mul_one] at e
  have hmem : evalW gT r.2 ∈ pcT gT 14 (k + 1) := by
    refine evalW_mem_pcT (k + 1) _ fun c hc => ?_
    have := List.all_eq_true.1 h2 c hc
    simp only [decide_eq_true_eq] at this
    rw [hr1] at this
    exact this
  rw [pow_two, e]; exact hmem

end CFSG.LeanEval.Ore.M3B
