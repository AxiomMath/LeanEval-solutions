module

public import LeanEval.Ore.Sporadic.HS.CheckLab
public import LeanEval.Ore.Sporadic.HS.Cls
public import LeanEval.Ore.Sporadic.HS.ClassSumHS
public import LeanEval.Ore.Sporadic.HS.CheckMisc
public import LeanEval.Ore.Sporadic.HS.Checks
public import LeanEval.Ore.Basic
public import CFSG.Blueprint.NativeSporadic
public import Mathlib.Tactic.IntervalCases
public import LeanEval.Ore.Sporadic.HS.CheckCls0_0
public import LeanEval.Ore.Sporadic.HS.CheckCls0_1
public import LeanEval.Ore.Sporadic.HS.CheckCls1_0
public import LeanEval.Ore.Sporadic.HS.CheckCls1_1
public import LeanEval.Ore.Sporadic.HS.CheckCls1_2
public import LeanEval.Ore.Sporadic.HS.CheckCls1_3
public import LeanEval.Ore.Sporadic.HS.CheckCls2_0
public import LeanEval.Ore.Sporadic.HS.CheckCls2_1
public import LeanEval.Ore.Sporadic.HS.CheckCls2_2
public import LeanEval.Ore.Sporadic.HS.CheckCls2_3
public import LeanEval.Ore.Sporadic.HS.CheckCls2_4
public import LeanEval.Ore.Sporadic.HS.CheckCls2_5
public import LeanEval.Ore.Sporadic.HS.CheckCls3_0
public import LeanEval.Ore.Sporadic.HS.CheckCls4_0
public import LeanEval.Ore.Sporadic.HS.CheckCls5_0
public import LeanEval.Ore.Sporadic.HS.CheckCls6_0
public import LeanEval.Ore.Sporadic.HS.CheckCls7_0
public import LeanEval.Ore.Sporadic.HS.CheckCls7_1
public import LeanEval.Ore.Sporadic.HS.CheckCls8_0
public import LeanEval.Ore.Sporadic.HS.CheckCls8_1
public import LeanEval.Ore.Sporadic.HS.CheckCls8_2
public import LeanEval.Ore.Sporadic.HS.CheckCls8_3
public import LeanEval.Ore.Sporadic.HS.CheckCls8_4
public import LeanEval.Ore.Sporadic.HS.CheckCls8_5
public import LeanEval.Ore.Sporadic.HS.CheckCls9_0
public import LeanEval.Ore.Sporadic.HS.CheckCls10_0
public import LeanEval.Ore.Sporadic.HS.CheckCls11_0
public import LeanEval.Ore.Sporadic.HS.CheckCls12_0
public import LeanEval.Ore.Sporadic.HS.CheckCls12_1
public import LeanEval.Ore.Sporadic.HS.CheckCls13_0
public import LeanEval.Ore.Sporadic.HS.CheckCls14_0
public import LeanEval.Ore.Sporadic.HS.CheckCls15_0
public import LeanEval.Ore.Sporadic.HS.CheckCls16_0
public import LeanEval.Ore.Sporadic.HS.CheckCls17_0
public import LeanEval.Ore.Sporadic.HS.CheckCls18_0
public import LeanEval.Ore.Sporadic.HS.CheckCls19_0
public import LeanEval.Ore.Sporadic.HS.CheckCls20_0
public import LeanEval.Ore.Sporadic.HS.CheckCls21_0
public import LeanEval.Ore.Sporadic.HS.CheckCls22_0
public import LeanEval.Ore.Sporadic.HS.CheckPair0
public import LeanEval.Ore.Sporadic.HS.CheckPair1
public import LeanEval.Ore.Sporadic.HS.CheckPair2
public import LeanEval.Ore.Sporadic.HS.CheckPair3
public import LeanEval.Ore.Sporadic.HS.CheckPair4
public import LeanEval.Ore.Sporadic.HS.CheckPair5
public import LeanEval.Ore.Sporadic.HS.CheckPair6
public import LeanEval.Ore.Sporadic.HS.CheckPair7
public import LeanEval.Ore.Sporadic.HS.CheckPair8
public import LeanEval.Ore.Sporadic.HS.CheckPair9
public import LeanEval.Ore.Sporadic.HS.CheckPair10
public import LeanEval.Ore.Sporadic.HS.CheckPair11
public import LeanEval.Ore.Sporadic.HS.CheckPair12
public import LeanEval.Ore.Sporadic.HS.CheckPair13
public import LeanEval.Ore.Sporadic.HS.CheckPair14
public import LeanEval.Ore.Sporadic.HS.CheckPair15
public import LeanEval.Ore.Sporadic.HS.CheckPair16
public import LeanEval.Ore.Sporadic.HS.CheckPair17
public import LeanEval.Ore.Sporadic.HS.CheckPair18
public import LeanEval.Ore.Sporadic.HS.CheckPair19
public import LeanEval.Ore.Sporadic.HS.CheckPair20
public import LeanEval.Ore.Sporadic.HS.CheckPair21

/-! # HS: assembly of the class-count chunks

Combines the generated chunk checks `CheckCls*` into the statements `clsAll_i`: the class-count tables `chunkCnt i c` agree with the target table `VSL` for all `c < 11`.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix CFSG.LeanEval.Ore.Class

theorem clsAll_0 : ∀ c < 11, chunkCnt 0 c = (VSL.getD 0 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 6
  · exact cls0_0 c hc (by omega) h0
  exact cls0_1 c hc (by omega) (by omega)

theorem clsAll_1 : ∀ c < 11, chunkCnt 1 c = (VSL.getD 1 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 3
  · exact cls1_0 c hc (by omega) h0
  by_cases h1 : c < 6
  · exact cls1_1 c hc (by omega) h1
  by_cases h2 : c < 9
  · exact cls1_2 c hc (by omega) h2
  exact cls1_3 c hc (by omega) (by omega)

theorem clsAll_2 : ∀ c < 11, chunkCnt 2 c = (VSL.getD 2 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 2
  · exact cls2_0 c hc (by omega) h0
  by_cases h1 : c < 4
  · exact cls2_1 c hc (by omega) h1
  by_cases h2 : c < 6
  · exact cls2_2 c hc (by omega) h2
  by_cases h3 : c < 8
  · exact cls2_3 c hc (by omega) h3
  by_cases h4 : c < 10
  · exact cls2_4 c hc (by omega) h4
  exact cls2_5 c hc (by omega) (by omega)

theorem clsAll_3 : ∀ c < 11, chunkCnt 3 c = (VSL.getD 3 []).getD c 0 := by
  intro c hc
  exact cls3_0 c hc (by omega) (by omega)

theorem clsAll_4 : ∀ c < 11, chunkCnt 4 c = (VSL.getD 4 []).getD c 0 := by
  intro c hc
  exact cls4_0 c hc (by omega) (by omega)

theorem clsAll_5 : ∀ c < 11, chunkCnt 5 c = (VSL.getD 5 []).getD c 0 := by
  intro c hc
  exact cls5_0 c hc (by omega) (by omega)

theorem clsAll_6 : ∀ c < 11, chunkCnt 6 c = (VSL.getD 6 []).getD c 0 := by
  intro c hc
  exact cls6_0 c hc (by omega) (by omega)

theorem clsAll_7 : ∀ c < 11, chunkCnt 7 c = (VSL.getD 7 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 6
  · exact cls7_0 c hc (by omega) h0
  exact cls7_1 c hc (by omega) (by omega)

theorem clsAll_8 : ∀ c < 11, chunkCnt 8 c = (VSL.getD 8 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 2
  · exact cls8_0 c hc (by omega) h0
  by_cases h1 : c < 4
  · exact cls8_1 c hc (by omega) h1
  by_cases h2 : c < 6
  · exact cls8_2 c hc (by omega) h2
  by_cases h3 : c < 8
  · exact cls8_3 c hc (by omega) h3
  by_cases h4 : c < 10
  · exact cls8_4 c hc (by omega) h4
  exact cls8_5 c hc (by omega) (by omega)

theorem clsAll_9 : ∀ c < 11, chunkCnt 9 c = (VSL.getD 9 []).getD c 0 := by
  intro c hc
  exact cls9_0 c hc (by omega) (by omega)

theorem clsAll_10 : ∀ c < 11, chunkCnt 10 c = (VSL.getD 10 []).getD c 0 := by
  intro c hc
  exact cls10_0 c hc (by omega) (by omega)

theorem clsAll_11 : ∀ c < 11, chunkCnt 11 c = (VSL.getD 11 []).getD c 0 := by
  intro c hc
  exact cls11_0 c hc (by omega) (by omega)

theorem clsAll_12 : ∀ c < 11, chunkCnt 12 c = (VSL.getD 12 []).getD c 0 := by
  intro c hc
  by_cases h0 : c < 6
  · exact cls12_0 c hc (by omega) h0
  exact cls12_1 c hc (by omega) (by omega)

theorem clsAll_13 : ∀ c < 11, chunkCnt 13 c = (VSL.getD 13 []).getD c 0 := by
  intro c hc
  exact cls13_0 c hc (by omega) (by omega)

theorem clsAll_14 : ∀ c < 11, chunkCnt 14 c = (VSL.getD 14 []).getD c 0 := by
  intro c hc
  exact cls14_0 c hc (by omega) (by omega)

theorem clsAll_15 : ∀ c < 11, chunkCnt 15 c = (VSL.getD 15 []).getD c 0 := by
  intro c hc
  exact cls15_0 c hc (by omega) (by omega)

theorem clsAll_16 : ∀ c < 11, chunkCnt 16 c = (VSL.getD 16 []).getD c 0 := by
  intro c hc
  exact cls16_0 c hc (by omega) (by omega)

theorem clsAll_17 : ∀ c < 11, chunkCnt 17 c = (VSL.getD 17 []).getD c 0 := by
  intro c hc
  exact cls17_0 c hc (by omega) (by omega)

theorem clsAll_18 : ∀ c < 11, chunkCnt 18 c = (VSL.getD 18 []).getD c 0 := by
  intro c hc
  exact cls18_0 c hc (by omega) (by omega)

theorem clsAll_19 : ∀ c < 11, chunkCnt 19 c = (VSL.getD 19 []).getD c 0 := by
  intro c hc
  exact cls19_0 c hc (by omega) (by omega)

theorem clsAll_20 : ∀ c < 11, chunkCnt 20 c = (VSL.getD 20 []).getD c 0 := by
  intro c hc
  exact cls20_0 c hc (by omega) (by omega)

theorem clsAll_21 : ∀ c < 11, chunkCnt 21 c = (VSL.getD 21 []).getD c 0 := by
  intro c hc
  exact cls21_0 c hc (by omega) (by omega)

theorem clsAll_22 : ∀ c < 11, chunkCnt 22 c = (VSL.getD 22 []).getD c 0 := by
  intro c hc
  exact cls22_0 c hc (by omega) (by omega)

theorem clsAll (k : ℕ) (hk : k < 23) : ∀ c < 11, chunkCnt k c = (VSL.getD k []).getD c 0 := by
  interval_cases k
  exacts [clsAll_0, clsAll_1, clsAll_2, clsAll_3, clsAll_4, clsAll_5, clsAll_6, clsAll_7, clsAll_8, clsAll_9, clsAll_10, clsAll_11, clsAll_12, clsAll_13, clsAll_14, clsAll_15, clsAll_16, clsAll_17, clsAll_18, clsAll_19, clsAll_20, clsAll_21, clsAll_22]

theorem pairRow_0 : ∀ b, 0 < b → b < 23 → pairCnt 0 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_0_1, pair_0_2, pair_0_3, pair_0_4, pair_0_5, pair_0_6, pair_0_7, pair_0_8, pair_0_9, pair_0_10, pair_0_11, pair_0_12, pair_0_13, pair_0_14, pair_0_15, pair_0_16, pair_0_17, pair_0_18, pair_0_19, pair_0_20, pair_0_21, pair_0_22]

theorem pairRow_1 : ∀ b, 1 < b → b < 23 → pairCnt 1 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_1_2, pair_1_3, pair_1_4, pair_1_5, pair_1_6, pair_1_7, pair_1_8, pair_1_9, pair_1_10, pair_1_11, pair_1_12, pair_1_13, pair_1_14, pair_1_15, pair_1_16, pair_1_17, pair_1_18, pair_1_19, pair_1_20, pair_1_21, pair_1_22]

theorem pairRow_2 : ∀ b, 2 < b → b < 23 → pairCnt 2 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_2_3, pair_2_4, pair_2_5, pair_2_6, pair_2_7, pair_2_8, pair_2_9, pair_2_10, pair_2_11, pair_2_12, pair_2_13, pair_2_14, pair_2_15, pair_2_16, pair_2_17, pair_2_18, pair_2_19, pair_2_20, pair_2_21, pair_2_22]

theorem pairRow_3 : ∀ b, 3 < b → b < 23 → pairCnt 3 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_3_4, pair_3_5, pair_3_6, pair_3_7, pair_3_8, pair_3_9, pair_3_10, pair_3_11, pair_3_12, pair_3_13, pair_3_14, pair_3_15, pair_3_16, pair_3_17, pair_3_18, pair_3_19, pair_3_20, pair_3_21, pair_3_22]

theorem pairRow_4 : ∀ b, 4 < b → b < 23 → pairCnt 4 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_4_5, pair_4_6, pair_4_7, pair_4_8, pair_4_9, pair_4_10, pair_4_11, pair_4_12, pair_4_13, pair_4_14, pair_4_15, pair_4_16, pair_4_17, pair_4_18, pair_4_19, pair_4_20, pair_4_21, pair_4_22]

theorem pairRow_5 : ∀ b, 5 < b → b < 23 → pairCnt 5 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_5_6, pair_5_7, pair_5_8, pair_5_9, pair_5_10, pair_5_11, pair_5_12, pair_5_13, pair_5_14, pair_5_15, pair_5_16, pair_5_17, pair_5_18, pair_5_19, pair_5_20, pair_5_21, pair_5_22]

theorem pairRow_6 : ∀ b, 6 < b → b < 23 → pairCnt 6 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_6_7, pair_6_8, pair_6_9, pair_6_10, pair_6_11, pair_6_12, pair_6_13, pair_6_14, pair_6_15, pair_6_16, pair_6_17, pair_6_18, pair_6_19, pair_6_20, pair_6_21, pair_6_22]

theorem pairRow_7 : ∀ b, 7 < b → b < 23 → pairCnt 7 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_7_8, pair_7_9, pair_7_10, pair_7_11, pair_7_12, pair_7_13, pair_7_14, pair_7_15, pair_7_16, pair_7_17, pair_7_18, pair_7_19, pair_7_20, pair_7_21, pair_7_22]

theorem pairRow_8 : ∀ b, 8 < b → b < 23 → pairCnt 8 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_8_9, pair_8_10, pair_8_11, pair_8_12, pair_8_13, pair_8_14, pair_8_15, pair_8_16, pair_8_17, pair_8_18, pair_8_19, pair_8_20, pair_8_21, pair_8_22]

theorem pairRow_9 : ∀ b, 9 < b → b < 23 → pairCnt 9 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_9_10, pair_9_11, pair_9_12, pair_9_13, pair_9_14, pair_9_15, pair_9_16, pair_9_17, pair_9_18, pair_9_19, pair_9_20, pair_9_21, pair_9_22]

theorem pairRow_10 : ∀ b, 10 < b → b < 23 → pairCnt 10 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_10_11, pair_10_12, pair_10_13, pair_10_14, pair_10_15, pair_10_16, pair_10_17, pair_10_18, pair_10_19, pair_10_20, pair_10_21, pair_10_22]

theorem pairRow_11 : ∀ b, 11 < b → b < 23 → pairCnt 11 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_11_12, pair_11_13, pair_11_14, pair_11_15, pair_11_16, pair_11_17, pair_11_18, pair_11_19, pair_11_20, pair_11_21, pair_11_22]

theorem pairRow_12 : ∀ b, 12 < b → b < 23 → pairCnt 12 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_12_13, pair_12_14, pair_12_15, pair_12_16, pair_12_17, pair_12_18, pair_12_19, pair_12_20, pair_12_21, pair_12_22]

theorem pairRow_13 : ∀ b, 13 < b → b < 23 → pairCnt 13 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_13_14, pair_13_15, pair_13_16, pair_13_17, pair_13_18, pair_13_19, pair_13_20, pair_13_21, pair_13_22]

theorem pairRow_14 : ∀ b, 14 < b → b < 23 → pairCnt 14 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_14_15, pair_14_16, pair_14_17, pair_14_18, pair_14_19, pair_14_20, pair_14_21, pair_14_22]

theorem pairRow_15 : ∀ b, 15 < b → b < 23 → pairCnt 15 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_15_16, pair_15_17, pair_15_18, pair_15_19, pair_15_20, pair_15_21, pair_15_22]

theorem pairRow_16 : ∀ b, 16 < b → b < 23 → pairCnt 16 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_16_17, pair_16_18, pair_16_19, pair_16_20, pair_16_21, pair_16_22]

theorem pairRow_17 : ∀ b, 17 < b → b < 23 → pairCnt 17 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_17_18, pair_17_19, pair_17_20, pair_17_21, pair_17_22]

theorem pairRow_18 : ∀ b, 18 < b → b < 23 → pairCnt 18 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_18_19, pair_18_20, pair_18_21, pair_18_22]

theorem pairRow_19 : ∀ b, 19 < b → b < 23 → pairCnt 19 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_19_20, pair_19_21, pair_19_22]

theorem pairRow_20 : ∀ b, 20 < b → b < 23 → pairCnt 20 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_20_21, pair_20_22]

theorem pairRow_21 : ∀ b, 21 < b → b < 23 → pairCnt 21 b = 0 := by
  intro b hab hb
  interval_cases b
  exacts [pair_21_22]

theorem pairAll : ∀ a b, a < b → b < 23 → pairCnt a b = 0 := by
  intro a b hab hb
  have ha : a < 22 := by omega
  interval_cases a
  exacts [pairRow_0 b hab hb, pairRow_1 b hab hb, pairRow_2 b hab hb, pairRow_3 b hab hb, pairRow_4 b hab hb, pairRow_5 b hab hb, pairRow_6 b hab hb, pairRow_7 b hab hb, pairRow_8 b hab hb, pairRow_9 b hab hb, pairRow_10 b hab hb, pairRow_11 b hab hb, pairRow_12 b hab hb, pairRow_13 b hab hb, pairRow_14 b hab hb, pairRow_15 b hab hb, pairRow_16 b hab hb, pairRow_17 b hab hb, pairRow_18 b hab hb, pairRow_19 b hab hb, pairRow_20 b hab hb, pairRow_21 b hab hb]


open Classical in
theorem card_cent_le (g : G0) (c : ℕ)
    (h : (Finset.univ.filter fun x : G0 => x * g * x⁻¹ = g).card ≤ c) :
    Nat.card (Subgroup.centralizer ({g} : Set G0)) ≤ c := by
  refine le_trans (le_of_eq ?_) h
  have e : Nat.card (Subgroup.centralizer ({g} : Set G0)) =
      Nat.card {x : G0 // x * g * x⁻¹ = g} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      rw [Subgroup.mem_centralizer_iff, mul_inv_eq_iff_eq_mul]
      simp only [Set.mem_singleton_iff, forall_eq]
      exact eq_comm)
  rw [e, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem cent_bound (k : ℕ) (hk : k < 23) :
    Nat.card (Subgroup.centralizer ({repG k} : Set G0)) ≤ CCL.getD k 0 := by
  classical
  apply card_cent_le
  have hch : ∀ c < 11, rootCnt (prsSelf (repTE k).F) (chunkL ELS0 100 c) = (VSL.getD k []).getD c 0 := by
    intro c hc
    have := clsAll k hk c hc
    exact this
  exact cent_of_chunks chainChecks labInv (act_repG k) 100 11 (CCL.getD k 0) len_ELS0 (VSL.getD k [])
    hch (sum_vs k hk)

theorem notconj_pair (a b : ℕ) (hab : a < b) (hb : b < 23) : ¬ IsConj (repG a) (repG b) := by
  refine notconj_of_chunks chainChecks labInv (act_repG a) (act_repG b) ((POL.getD a []).getD b 0)
    1100 1 len_ELS0_1100 [0] ?_ (by simp)
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 : chunkL ELS0 1100 0 = ELS0 := by
    simp only [chunkL, Nat.mul_zero, List.drop_zero]
    exact List.take_of_length_le (by have := len_ELS0_1100; omega)
  rw [h1]
  exact pairAll a b hab hb

theorem repG_ne_one (k : ℕ) (hk : k < 23) : repG k ≠ 1 := by
  intro h1
  have hA := act_repG k
  rw [h1] at hA
  have hm := (List.any_eq_true.1 (moved_all k hk))
  obtain ⟨x, hx, hxne⟩ := hm
  have hx' : x < 1100 := List.mem_range.1 hx
  obtain ⟨hlt, hv⟩ := hA x hx'
  rw [one_smul] at hv
  have := PV_inj ptsOK_true hlt hx' hv.symm
  simp at hxne
  exact hxne this.symm.symm

theorem ore_G0 : commutatorSet G0 = Set.univ := by
  classical
  have hcov := class_cover (G := G0) (m := 23) (fun k => repG k.val) (fun k => CCL.getD k.val 0)
    (fun k => repG_ne_one k.val k.2) (fun k => cent_bound k.val k.2)
    (fun j k hjk h => by
      rcases lt_or_gt_of_ne (fun e : j.val = k.val => hjk (Fin.ext e)) with h1 | h1
      · exact notconj_pair j.val k.val h1 k.2 h
      · exact notconj_pair k.val j.val h1 j.2 h.symm)
    (by
      have hc : Fintype.card G0 = 44352000 := by
        rw [← Nat.card_eq_fintype_card]; exact card_G0
      rw [hc]; exact sumOK)
  refine ore_of_class_cover (fun k : Fin 23 => repG k.val) hcov fun k => ?_
  rw [repG_comm]
  exact ⟨_, _, rfl⟩

end CFSG.LeanEval.Ore.HS
