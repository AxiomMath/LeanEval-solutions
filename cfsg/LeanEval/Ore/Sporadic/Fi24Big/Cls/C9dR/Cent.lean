module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Final
public import LeanEval.Ore.Sporadic.Fi24Big.Orb24Final
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fcall
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C9dR.Fix

public section

namespace CFSG.LeanEval.Ore.Fi24S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

/-- **Centraliser bound** for the representative with letter word `C9dR_rw`. -/
@[expose] def C9dR_rw : List ℕ := [4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1, 4, 14, 8, 15, 5, 14, 16, 1]
@[expose] def C9dR_cw : List ℕ := [16, 3, 14, 24, 3, 4, 10, 12, 12, 21, 5, 21, 22, 9, 22, 8, 13, 21, 23, 21, 14, 22, 20, 19, 25]

theorem C9dR_valid : (Fi24Tables.pathR fi24_checks).Valid C9dR_cs := valid_of_chk (by decide +kernel)

theorem C9dR_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C9dR_cs j =
    piF (evS (C9dR_cw ++ C9dR_rw ++ invW C9dR_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C9dR_h0m : (fun z => (Fi24Tables.pathR fi24_checks).ev C9dR_cs z)^[3] 0 = 0 := by decide +kernel

theorem C9dR_hfrc : ∀ i < 6, ∀ e j, C9dR_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C9dR_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C9dR_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C9dR_frc] at h; done)

theorem C9dR_cent : Nat.card (Subgroup.centralizer ({wordElt C9dR_rw} : Set J)) ≤ 59049 :=
  le_trans (cent_restricted_orb C9dR_rw C9dR_cw (by decide) (by decide) C9dR_valid C9dR_hb 9 1 C9dR_frc C9dR_A 3 C9dR_F
    (by decide) (c := 1485) (by decide) C9dR_fixok C9dR_h0m
    (fun a ha => fixChk_spec (List.all_eq_true.1 C9dR_fchk a ha)) C9dR_hfrc
    C9dR_R C9dR_Fo C9dR_Ys C9dR_hY C9dR_hFo C9dR_hR C9dR_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
