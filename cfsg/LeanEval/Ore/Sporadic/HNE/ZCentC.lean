module

public import LeanEval.Ore.Sporadic.HNE.ZCent
public import LeanEval.Ore.Sporadic.HNE.Model2
public import LeanEval.Ore.Sporadic.HNE.Local
public import CFSG.Sporadic.HNOddCore.CTILocal
public import CFSG.Sporadic.HNOddCore.InvRow4b

set_option maxRecDepth 100000

/-!
# `C(2B)`: the central involution `z` of `E = <h1,h2>` is a `2B` element, `|C_J(z)| = 3686400`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN
  CFSG.Sporadic.LySchreier

theorem E4_le_cent : E4 ≤ Subgroup.centralizer ({zJ} : Set JH) := by
  unfold E4
  rw [Subgroup.closure_le]
  intro g hg
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  rcases hg with h0 | h1
  · rw [h0]; exact zJ_comm0
  · rw [Set.mem_singleton_iff] at h1
    rw [h1]; exact zJ_comm1

end CFSG.LeanEval.Ore.HNE
