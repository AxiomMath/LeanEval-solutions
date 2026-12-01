module

public import LeanEval.Ore.Sporadic.B3B.P2N2
public import LeanEval.Ore.Sporadic.B3B.P2cls0
public import LeanEval.Ore.Sporadic.B3B.P2cls1
public import LeanEval.Ore.Sporadic.B3B.P2cls2
public import LeanEval.Ore.Sporadic.B3B.P2cls3
public import LeanEval.Ore.Sporadic.B3B.P2cls4
public import LeanEval.Ore.Sporadic.B3B.P2cls5
public import LeanEval.Ore.Sporadic.B3B.P2cls6
public import LeanEval.Ore.Sporadic.B3B.P2cls7
public import LeanEval.Ore.Sporadic.B3B.P2cls8
public import LeanEval.Ore.Sporadic.B3B.P2cls9
public import LeanEval.Ore.Sporadic.B3B.P2cls10
public import LeanEval.Ore.Sporadic.B3B.P2cls11
public import LeanEval.Ore.Sporadic.B3B.P2cls12
public import LeanEval.Ore.Sporadic.B3B.P2cls13
public import LeanEval.Ore.Sporadic.B3B.P2cls14
public import LeanEval.Ore.Sporadic.B3B.P2cls15

/-!
# B3B model: every Sylow-2 table element is covered or conjugate to a residual representative (kernel check in `NM`)
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

theorem nclsCheck_all {k : ℕ} (hk : k < 8192) : nclsCheck k = true := by
  have h : ∀ c < 16, ∀ d < 512, nclsCheck (c * 512 + d) = true := by
    intro c hc d hd
    interval_cases c
    · exact List.all_eq_true.1 clsfchunk0 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk1 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk2 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk3 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk4 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk5 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk6 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk7 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk8 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk9 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk10 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk11 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk12 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk13 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk14 d (List.mem_range.2 hd)
    · exact List.all_eq_true.1 clsfchunk15 d (List.mem_range.2 hd)
  have := h (k / 512) (by omega) (k % 512) (Nat.mod_lt _ (by norm_num))
  rwa [show k / 512 * 512 + k % 512 = k by omega] at this

end CFSG.LeanEval.Ore.B3B.H3a
