module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.P103_104.Sall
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

theorem P103_104_valid : (Fi24Tables.pathR fi24_checks).Valid P103_104_cs := valid_of_chk (by decide +kernel)
theorem P103_104_valid2 : (Fi24Tables.pathR fi24_checks).Valid P103_104_cs2 := valid_of_chk (by decide +kernel)

theorem P103_104_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P103_104_cs j =
    piF (evS (P103_104_cw1 ++ P103_104_rw1 ++ invW P103_104_cw1).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P103_104_hb2 : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev P103_104_cs2 j =
    piF (evS (P103_104_cw2 ++ P103_104_rw2 ++ invW P103_104_cw2).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem P103_104_hfrc : ∀ i < 6, ∀ e j, P103_104_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev P103_104_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [P103_104_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [P103_104_frc] at h; done)

theorem P103_104_nc : ¬ IsConj (wordElt P103_104_rw1) (wordElt P103_104_rw2) :=
  nonconj_of_search P103_104_rw1 P103_104_cw1 P103_104_rw2 P103_104_cw2 (by decide) (by decide) (by decide) (by decide)
    P103_104_valid P103_104_valid2 P103_104_hb P103_104_hb2 42 1 P103_104_frc P103_104_hfrc
    (sub_six_zero P103_104_cfg (fun t ht => List.all_eq_true.1 P103_104_scan t ht))

end CFSG.LeanEval.Ore.Fi24S
