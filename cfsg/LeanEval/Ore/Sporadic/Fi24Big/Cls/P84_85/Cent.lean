module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P84_85.Sall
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

theorem P84_85_valid : (Fi24Tables.pathR fi24_checks).Valid P84_85_cs := valid_of_chk (by decide +kernel)
theorem P84_85_valid2 : (Fi24Tables.pathR fi24_checks).Valid P84_85_cs2 := valid_of_chk (by decide +kernel)

theorem P84_85_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P84_85_cs j =
    piF (evS (P84_85_cw1 ++ P84_85_rw1 ++ invW P84_85_cw1).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P84_85_hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P84_85_cs2 j =
    piF (evS (P84_85_cw2 ++ P84_85_rw2 ++ invW P84_85_cw2).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P84_85_hfrc : ∀ i < 6, ∀ e j, P84_85_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev P84_85_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [P84_85_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [P84_85_frc] at h; done)

theorem P84_85_nc : ¬ IsConj (wordElt P84_85_rw1) (wordElt P84_85_rw2) :=
  nonconj_of_search P84_85_rw1 P84_85_cw1 P84_85_rw2 P84_85_cw2 (by decide) (by decide) (by decide) (by decide)
    P84_85_valid P84_85_valid2 P84_85_hb P84_85_hb2 27 1 P84_85_frc P84_85_hfrc
    (sub_six_zero P84_85_cfg (fun t ht => List.all_eq_true.1 P84_85_scan t ht))

end CFSG.LeanEval.Ore.Fi24S
