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

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
theorem trace_one : Matrix.trace (matJ (1 : JH)) = 3 := by
  have : matJ (1 : JH) = 1 := rfl
  rw [this, Matrix.trace_one]
  simp
  decide

theorem zJ_ne : zJ ≠ 1 := by
  intro h
  have := trace_zJ
  rw [h, trace_one] at this
  exact absurd this (by decide)


end CFSG.LeanEval.Ore.HNE
