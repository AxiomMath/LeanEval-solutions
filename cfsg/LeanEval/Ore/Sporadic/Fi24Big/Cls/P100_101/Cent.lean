module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P100_101.Sall
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

theorem P100_101_valid : (Fi24Tables.pathR fi24_checks).Valid P100_101_cs := valid_of_chk (by decide +kernel)
theorem P100_101_valid2 : (Fi24Tables.pathR fi24_checks).Valid P100_101_cs2 := valid_of_chk (by decide +kernel)

theorem P100_101_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P100_101_cs j =
    piF (evS (P100_101_cw1 ++ P100_101_rw1 ++ invW P100_101_cw1).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P100_101_hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P100_101_cs2 j =
    piF (evS (P100_101_cw2 ++ P100_101_rw2 ++ invW P100_101_cw2).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P100_101_hfrc : ∀ i < 6, ∀ e j, P100_101_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev P100_101_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [P100_101_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [P100_101_frc] at h; done)

theorem P100_101_nc : ¬ IsConj (wordElt P100_101_rw1) (wordElt P100_101_rw2) :=
  nonconj_of_search P100_101_rw1 P100_101_cw1 P100_101_rw2 P100_101_cw2 (by decide) (by decide) (by decide) (by decide)
    P100_101_valid P100_101_valid2 P100_101_hb P100_101_hb2 39 1 P100_101_frc P100_101_hfrc
    (sub_six_zero P100_101_cfg (fun t ht => List.all_eq_true.1 P100_101_scan t ht))

end CFSG.LeanEval.Ore.Fi24S
