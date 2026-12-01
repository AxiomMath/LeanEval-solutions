module

public import LeanEval.Ore.Sporadic.HeC.SetsNd
public import LeanEval.Ore.Sporadic.HeC.SetsChkN0
public import LeanEval.Ore.Sporadic.HeC.SetsChkN1
public import LeanEval.Ore.Sporadic.HeC.SetsChkN2
public import LeanEval.Ore.Sporadic.HeC.SetsChkN3
public import LeanEval.Ore.Sporadic.HeC.SetsChkN4
public import LeanEval.Ore.Sporadic.HeC.SetsChkN5
public import LeanEval.Ore.Sporadic.HeC.SetsChkN6
public import LeanEval.Ore.Sporadic.HeC.SetsChkN7

public section

namespace CFSG.LeanEval.Ore.HeC

open CFSG.Sporadic.He CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.KS.PEnum CFSG.KD.HeOrb CFSG.KC.HeOrb

theorem fsets_len : Fsets.length = 2058 := by decide +kernel

theorem fsets_nodup : Fsets.Nodup := by
  apply nodup_of_ndRow
  intro i hi
  rw [fsets_len] at hi
  have hs : ∀ r, r < 8 → ndShard r = true := by
    intro r hr
    interval_cases r
    · exact ndShard_0
    · exact ndShard_1
    · exact ndShard_2
    · exact ndShard_3
    · exact ndShard_4
    · exact ndShard_5
    · exact ndShard_6
    · exact ndShard_7
  have h := hs (i % 8) (Nat.mod_lt _ (by norm_num))
  unfold ndShard at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 hi)
  simpa using this

end CFSG.LeanEval.Ore.HeC
