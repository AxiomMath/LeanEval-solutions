module

public import LeanEval.Ore.Sporadic.MLoc.CgW.P19x1.Main
public import LeanEval.Ore.Sporadic.MLoc.CgW.P19x1.Words
public import LeanEval.Ore.Sporadic.MWord.DihGlue

/-!
# Witness `X` of order 38 in `C(tGmat)` with `X ^ 19 ∉ {1, tGmat}` (kd-certified)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19x1 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

/-- The witness `X`, the element of `Gmat` given by the word `wx`; it has order `38` and centralises `tGmat`. -/
@[expose] noncomputable def X : Gmat := gw wx

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

/-- `X` commutes with `tGmat` (kd-certified). -/
theorem X_comm : X * tGmat = tGmat * X := by
  have E := P19x1_eq
  have h : gw (wx ++ [Native.Gen.rho (false, 0, 191)]) = gw ([Native.Gen.rho (false, 0, 191)] ++ wx) :=
    Subtype.ext E.1
  have ht : gw [Native.Gen.rho (false, 0, 191)] = tGmat := gw_tStarW
  rw [gw_append, gw_append, ht] at h
  exact h.symm

/-- `X ^ 38 = 1` (kd-certified). -/
theorem X_pow : X ^ 38 = 1 := by
  have E := P19x1_eq
  have h : gw (List.replicate 38 wx).flatten = gw [] := Subtype.ext E.2.1
  rw [DihGlue.gw_flatten_replicate, gw_nil] at h
  exact h

/-- `X ^ 19 ≠ tGmat` (kd-certified). -/
theorem X_half_ne_t : X ^ 19 ≠ tGmat := by
  intro h
  have E := P19x1_eq
  have hne : wordLin (List.replicate 19 wx).flatten ≠ wordLin [Native.Gen.rho (false, 0, 191)] := E.2.2.1
  apply hne
  have : gw (List.replicate 19 wx).flatten = gw [Native.Gen.rho (false, 0, 191)] := by
    have ht : gw [Native.Gen.rho (false, 0, 191)] = tGmat := gw_tStarW
    rw [DihGlue.gw_flatten_replicate, ht]; exact h
  exact congrArg Subtype.val this

/-- `X ^ 19 ≠ 1` (kd-certified). -/
theorem X_half_ne_one : X ^ 19 ≠ 1 := by
  intro h
  have E := P19x1_eq
  have hne : wordLin (List.replicate 19 wx).flatten ≠ wordLin [] := E.2.2.2.1
  apply hne
  have : gw (List.replicate 19 wx).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  exact congrArg Subtype.val this

/-- `X ^ 2 ≠ 1` (kd-certified). -/
theorem X_sq_ne_one : X ^ 2 ≠ 1 := by
  intro h
  have E := P19x1_eq
  have hne : wordLin (List.replicate 2 wx).flatten ≠ wordLin [] := E.2.2.2.2
  apply hne
  have : gw (List.replicate 2 wx).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  exact congrArg Subtype.val this

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P19
