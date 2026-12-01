module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C29b.Final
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

/-- **Centraliser bound** for the representative with letter word `C29b_rw`. -/
@[expose] def C29b_rw : List ℕ := [19, 22, 7, 21, 0, 19, 12, 10, 19, 22, 7, 21, 0, 19, 12, 10]
@[expose] def C29b_cw : List ℕ := [13, 5, 14, 19, 0, 7, 5, 25, 15, 4, 14, 11, 24, 20, 11, 21, 22, 14, 14, 21, 14, 23, 18, 24]

theorem C29b_valid : (Fi24Tables.pathR fi24_checks).Valid C29b_cs := valid_of_chk (by decide +kernel)

theorem C29b_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C29b_cs j =
    piF (evS (C29b_cw ++ C29b_rw ++ invW C29b_cw).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel

theorem C29b_hfrc : ∀ i < 6, ∀ e j, C29b_frc i = some (e, j) → j < i ∧
    (fun z => (Fi24Tables.pathR fi24_checks).ev C29b_cs z)^[e] j = i := by
  intro i hi e j h
  interval_cases i
  all_goals first
    | (simp [C29b_frc, Prod.ext_iff] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by norm_num, by decide +kernel⟩)
    | (exfalso; simp [C29b_frc] at h; done)

theorem C29b_cent : Nat.card (Subgroup.centralizer ({wordElt C29b_rw} : Set J)) ≤ 29 :=
  le_trans (cent_plain C29b_rw C29b_cw (by decide) (by decide) C29b_valid C29b_hb 29 1 C29b_frc C29b_A
    C29b_hfrc C29b_hA) (by decide)

end CFSG.LeanEval.Ore.Fi24S
