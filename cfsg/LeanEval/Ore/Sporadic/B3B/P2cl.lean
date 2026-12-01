module

public import LeanEval.Ore.Sporadic.B3B.P2clDef
public import LeanEval.Ore.Sporadic.B3B.P2clc0
public import LeanEval.Ore.Sporadic.B3B.P2clc1
public import LeanEval.Ore.Sporadic.B3B.P2clc2
public import LeanEval.Ore.Sporadic.B3B.P2clc3
public import LeanEval.Ore.Sporadic.B3B.P2clc4
public import LeanEval.Ore.Sporadic.B3B.P2clc5
public import LeanEval.Ore.Sporadic.B3B.P2clc6
public import LeanEval.Ore.Sporadic.B3B.P2clc7
public import LeanEval.Ore.Sporadic.B3B.P2clc8
public import LeanEval.Ore.Sporadic.B3B.P2clc9
public import LeanEval.Ore.Sporadic.B3B.P2clc10
public import LeanEval.Ore.Sporadic.B3B.P2clc11
public import LeanEval.Ore.Sporadic.B3B.P2clc12
public import LeanEval.Ore.Sporadic.B3B.P2clc13
public import LeanEval.Ore.Sporadic.B3B.P2clc14
public import LeanEval.Ore.Sporadic.B3B.P2clc15

/-!
# B3B model: the Sylow-2 table is closed under right multiplication by the four generators (kernel check in `NM`)

Checked in 16 chunks of 512 table entries each (one kernel declaration per chunk keeps memory bounded).
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem clOK_all {k : ℕ} (hk : k < 8192) : clOK k = true := by
  have h : ∀ c < 16, ∀ d < 512, clOK (c * 512 + d) = true := by
    intro c hc d hd
    interval_cases c
    · exact List.all_eq_true.1 clchunk0 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk1 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk2 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk3 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk4 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk5 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk6 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk7 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk8 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk9 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk10 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk11 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk12 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk13 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk14 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clchunk15 d (List.mem_range.2 hd)
  have := h (k / 512) (by omega) (k % 512) (Nat.mod_lt _ (by norm_num))
  rwa [show k / 512 * 512 + k % 512 = k by omega] at this

theorem cl_facts {k l : ℕ} (hk : k < 8192) (hl : l < 4) :
    pnx k l < 8192 ∧ mOf (pcode k) * PGM.getD l 1 = mOf (pcode (pnx k l)) := by
  have h := List.all_eq_true.1 (clOK_all hk) l (List.mem_range.2 hl)
  simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  rw [PGM_eq l hl, ← toM_nOf, ← toM_nOf, ← toM_nmul, h.2]

end CFSG.LeanEval.Ore.B3B.H3a
