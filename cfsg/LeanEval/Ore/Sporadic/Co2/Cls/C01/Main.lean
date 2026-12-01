module

public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Data
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase1
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase2
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase3
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase4
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KBase5
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_1
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_2
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_3
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_4
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_5
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_6
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_7
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_8
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_9
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_10
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_0_11
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_1_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_1_1
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_1_2
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_1_3
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_1_4
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_2_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_2_1
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_2_2
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_2_3
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_2_4
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_3_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_4_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.KE_5_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Misc
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_0_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_1_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_2_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_3_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_4_0
public import LeanEval.Ore.Sporadic.Co2.Cls.C01.Rc_5_0

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.C01

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native

theorem hce0 : chunksAll (kEntI DD Std.cd0 kdata 0) [0, 200, 400, 600, 800, 1000, 1200, 1400, 1600, 1800, 2000, 2200, 2300] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_0_0, ke_0_1, ke_0_2, ke_0_3, ke_0_4, ke_0_5, ke_0_6, ke_0_7, ke_0_8, ke_0_9, ke_0_10, ke_0_11, and_true]
  omega

theorem hce1 : chunksAll (kEntI DD Std.cd0 kdata 1) [0, 200, 400, 600, 800, 891] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_1_0, ke_1_1, ke_1_2, ke_1_3, ke_1_4, and_true]
  omega

theorem hce2 : chunksAll (kEntI DD Std.cd0 kdata 2) [0, 200, 400, 600, 800, 896] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_2_0, ke_2_1, ke_2_2, ke_2_3, ke_2_4, and_true]
  omega

theorem hce3 : chunksAll (kEntI DD Std.cd0 kdata 3) [0, 192] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_3_0, and_true]
  omega

theorem hce4 : chunksAll (kEntI DD Std.cd0 kdata 4) [0, 10] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_4_0, and_true]
  omega

theorem hce5 : chunksAll (kEntI DD Std.cd0 kdata 5) [0, 12] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, ke_5_0, and_true]
  omega

theorem hk : ∀ k < kdata.m, kLevelOK DD Std.cd0 kdata k = true := by
  intro k hk
  have : kdata.m = 6 := rfl
  rw [this] at hk
  interval_cases k
  · exact kLevelOK_of_parts klb0 (kEntAll_of_chunks [0, 200, 400, 600, 800, 1000, 1200, 1400, 1600, 1800, 2000, 2200, 2300] (by rfl) (by decide +kernel) hce0)
  · exact kLevelOK_of_parts klb1 (kEntAll_of_chunks [0, 200, 400, 600, 800, 891] (by rfl) (by decide +kernel) hce1)
  · exact kLevelOK_of_parts klb2 (kEntAll_of_chunks [0, 200, 400, 600, 800, 896] (by rfl) (by decide +kernel) hce2)
  · exact kLevelOK_of_parts klb3 (kEntAll_of_chunks [0, 192] (by rfl) (by decide +kernel) hce3)
  · exact kLevelOK_of_parts klb4 (kEntAll_of_chunks [0, 10] (by rfl) (by decide +kernel) hce4)
  · exact kLevelOK_of_parts klb5 (kEntAll_of_chunks [0, 12] (by rfl) (by decide +kernel) hce5)

theorem hc0 : chunksAll (kRefOK DD Std.cd0 Mt kdata 0) [0, 2300] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_0_0, and_true]
  omega

theorem hc1 : chunksAll (kRefOK DD Std.cd0 Mt kdata 1) [0, 891] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_1_0, and_true]
  omega

theorem hc2 : chunksAll (kRefOK DD Std.cd0 Mt kdata 2) [0, 896] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_2_0, and_true]
  omega

theorem hc3 : chunksAll (kRefOK DD Std.cd0 Mt kdata 3) [0, 192] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_3_0, and_true]
  omega

theorem hc4 : chunksAll (kRefOK DD Std.cd0 Mt kdata 4) [0, 10] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_4_0, and_true]
  omega

theorem hc5 : chunksAll (kRefOK DD Std.cd0 Mt kdata 5) [0, 12] = true := by
  simp only [chunksAll, Bool.and_eq_true, decide_eq_true_eq, rc_5_0, and_true]
  omega

theorem hrefs : ∀ k < kdata.m, kRefAll DD Std.cd0 Mt kdata k = true := by
  intro k hk
  have : kdata.m = 6 := rfl
  rw [this] at hk
  interval_cases k
  · exact kRefAll_of_chunks [0, 2300] (by rfl) (by decide +kernel) hc0
  · exact kRefAll_of_chunks [0, 891] (by rfl) (by decide +kernel) hc1
  · exact kRefAll_of_chunks [0, 896] (by rfl) (by decide +kernel) hc2
  · exact kRefAll_of_chunks [0, 192] (by rfl) (by decide +kernel) hc3
  · exact kRefAll_of_chunks [0, 10] (by rfl) (by decide +kernel) hc4
  · exact kRefAll_of_chunks [0, 12] (by rfl) (by decide +kernel) hc5
theorem cls : ∃ r : J DD, RepL DD (evalWL DD kdata.rw) r ∧ Nat.card ↥(Subgroup.centralizer ({r} : Set (J DD))) ≤ 42305421312000 ∧
    r ∈ commutatorSet (J DD) ∧ sigS DD (Y0of Std.cd0) r = sigLit := by
  obtain ⟨r, hr, hb, hc, hs⟩ := class_ok hBD hMt hMl hMr Std.CF Std.hbs Std.hlev hk hrefs wx wy commOK
  refine ⟨r, hr, ?_, hc, ?_⟩
  · refine hb.trans (le_of_eq ?_)
    have hm : kdata.m = 6 := rfl
    rw [hm, prod_range_map, cntOK]
    norm_num [cnts]
  · rw [hs, sigOK]

end CFSG.LeanEval.Ore.Co2M.C01
