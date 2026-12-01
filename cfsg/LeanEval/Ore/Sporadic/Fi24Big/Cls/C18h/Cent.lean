module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C18h.Final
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

/-- **Centraliser bound** for the representative with letter word `C18h_rw`. -/
@[expose] def C18h_rw : List ℕ := [24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3, 24, 14, 15, 20, 12, 25, 6, 3]
@[expose] def C18h_cw : List ℕ := [11, 0, 5, 18, 0, 4, 6, 8, 16, 24, 7, 13, 19, 11, 25, 16, 9, 12, 14, 18, 15, 19, 24, 21, 24]

theorem C18h_valid : (Fi24Tables.pathR fi24_checks).Valid C18h_cs := valid_of_chk (by decide +kernel)

theorem C18h_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C18h_cs j =
    piF (evS (C18h_cw ++ C18h_rw ++ invW C18h_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C18h_hfrc : ∀ i < 6, ∀ e j, C18h_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C18h_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C18h_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C18h_frc] at h; done)

theorem C18h_cent : Nat.card (Subgroup.centralizer ({wordElt C18h_rw} : Set J)) ≤ 108 :=
  le_trans (cent_plain C18h_rw C18h_cw (by decide) (by decide) C18h_valid C18h_hb 18 1 C18h_frc C18h_A
    C18h_hfrc C18h_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
