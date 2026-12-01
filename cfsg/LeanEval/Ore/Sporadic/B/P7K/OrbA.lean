module

public import LeanEval.Ore.Sporadic.B.P7K.OrbStrip
public import LeanEval.Ore.Sporadic.B.P7K.OrbChk

/-!
# P7K: the matrix identities `B_W · M_i = R_i · B_W`
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.P7K

open CFSG.KC.BM CFSG.KC.BM.SL

/-- the five generator matrices as strip lists -/
@[expose] noncomputable def MS (i : ℕ) : List ℕ :=
  if i = 0 then SevenLocal.s3 else if i = 1 then SevenLocal.s4 else if i = 2 then SevenLocal.f
  else if i = 3 then SevenLocal.u1 else SevenLocal.u2

theorem wf_MS : ∀ i < 5, wfMat (MS i) = true := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact wf_s3
  · exact wf_s4
  · exact wf_f
  · exact wf_u1
  · exact wf_u2

theorem wf_BW : wfMat (stripsOf BWR) = true := by decide +kernel

theorem blk_BW : ∀ s < 69, (blockOf BWR s).length = rowsSn 4370 s := by
  have h : (List.range 69).all (fun s => (blockOf BWR s).length == rowsSn 4370 s) = true := by
    decide +kernel
  intro s hs
  exact beq_iff_eq.1 (List.all_eq_true.1 h s (List.mem_range.2 hs))

theorem wf_RR : ∀ i < 5, wfMat (stripsOf (RRn i)) = true := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem blk_RR : ∀ i < 5, ∀ s < 69, (blockOf (RRn i) s).length = rowsSn 4370 s := by
  have h : (List.range 5).all (fun i => (List.range 69).all
      (fun s => (blockOf (RRn i) s).length == rowsSn 4370 s)) = true := by
    decide +kernel
  intro i hi s hs
  exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) s
    (List.mem_range.2 hs))

theorem comm_A (i : ℕ) (hi : i < 5) :
    (stripsOf BWR).map (mulSn 4370 (MS i)) = (stripsOf (RRn i)).map (mulSn 4370 (stripsOf BWR)) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end CFSG.LeanEval.Ore.P7K
