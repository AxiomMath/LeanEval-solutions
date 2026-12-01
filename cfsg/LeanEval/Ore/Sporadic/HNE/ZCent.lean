module

public import LeanEval.Ore.Sporadic.HNE.E4Z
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

theorem hg4_mem (i : ℕ) : hg4 i ∈ E4 := by
  unfold hg4
  split_ifs
  · exact h0_mem
  · exact h1_mem
  · exact E4.one_mem

theorem evalWord_mem (w : List ℤ) : evalWord hg4 w ∈ E4 := by
  unfold evalWord
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  unfold letterVal
  split_ifs
  · exact hg4_mem _
  · exact E4.inv_mem (hg4_mem _)

/-- the central involution -/
@[expose] noncomputable def zJ : JH := evalWord hg4 zW

theorem zJ_mem : zJ ∈ E4 := evalWord_mem zW

theorem PR_PZ : PR PZ zJ := PR_PW PR_Gh PR_GhI zW

theorem zJ_sq : zJ * zJ = 1 := by
  have h := PR_PZ.mul PR_PZ
  rw [zsq_ok] at h
  exact PR.unique h PR.one

theorem zJ_comm0 : zJ * hGen 4 0 = hGen 4 0 * zJ := by
  have h1 := PR_PZ.mul PR_Eh0
  have h2 := PR_Eh0.mul PR_PZ
  rw [← zc0_ok] at h2
  exact PR.unique h1 h2

theorem zJ_comm1 : zJ * hGen 4 1 = hGen 4 1 * zJ := by
  have h1 := PR_PZ.mul PR_Eh1
  have h2 := PR_Eh1.mul PR_PZ
  rw [← zc1_ok] at h2
  exact PR.unique h1 h2

theorem natCast_zero_of_mod {n : ℕ} (h : n % 5 = 0) : (n : ZMod 5) = 0 := by
  rw [← ZMod.natCast_mod, h]; rfl

theorem trace_zJ : Matrix.trace (matJ zJ) = 0 := by
  rw [trace_matJ PR_PZ]
  exact natCast_zero_of_mod ztr_ok

theorem trace_aJ : Matrix.trace (matJ aJ) = 1 := by
  rw [trace_matJ PR_A]
  have : (trD 133 pA : ZMod 5) = ((trD 133 pA % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod _ _).symm
  rw [this, atr_ok]; rfl


end CFSG.LeanEval.Ore.HNE
