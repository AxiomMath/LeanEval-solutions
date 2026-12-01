module

public import LeanEval.Ore.Sporadic.MLoc.CgW.P23x1.Main
public import LeanEval.Ore.Sporadic.MLoc.CgW.P23x1.Words
public import LeanEval.Ore.Sporadic.MWord.DihGlue
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSeven

/-!
# Witness `X` of order 46 in `C(tGmat)` with `X ^ 23 ∉ {1, tGmat}` (kd-certified)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P23

open CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P23x1 CFSG.Monster CFSG.Monster.AxisCount CFSG.YGroups.Y443 CFSG.YGroups.Y443Native
  CFSG.Monster.Generated CFSG.Monster.Existence CFSG.LeanEval.Ore
  CFSG.AGLEmbedding.Norton.MON5_7 CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.Applications.LeanEval.Ore.Sporadic.MWord

/-- The witness `X`, the element of `Gmat` given by the word `wx`; it has order `46` and centralises `tGmat`. -/
@[expose] noncomputable def X : Gmat := gw wx

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

/-- `X` commutes with `tGmat` (kd-certified). -/
theorem X_comm : X * tGmat = tGmat * X := by
  have E := P23x1_eq
  have h : gw (wx ++ [Native.Gen.rho (false, 0, 191)]) = gw ([Native.Gen.rho (false, 0, 191)] ++ wx) :=
    Subtype.ext E.1
  have ht : gw [Native.Gen.rho (false, 0, 191)] = tGmat := gw_tStarW
  rw [gw_append, gw_append, ht] at h
  exact h.symm

/-- `X ^ 46 = 1` (kd-certified). -/
theorem X_pow : X ^ 46 = 1 := by
  have E := P23x1_eq
  have h : gw (List.replicate 46 wx).flatten = gw [] := Subtype.ext E.2.1
  rw [DihGlue.gw_flatten_replicate, gw_nil] at h
  exact h

/-- `X ^ 23 ≠ tGmat` (kd-certified). -/
theorem X_half_ne_t : X ^ 23 ≠ tGmat := by
  intro h
  have E := P23x1_eq
  have hne : wordLin (List.replicate 23 wx).flatten ≠ wordLin [Native.Gen.rho (false, 0, 191)] := E.2.2.2.2.1
  apply hne
  have : gw (List.replicate 23 wx).flatten = gw [Native.Gen.rho (false, 0, 191)] := by
    have ht : gw [Native.Gen.rho (false, 0, 191)] = tGmat := gw_tStarW
    rw [DihGlue.gw_flatten_replicate, ht]; exact h
  exact congrArg Subtype.val this

/-- `X ^ 23 ≠ 1` (kd-certified). -/
theorem X_half_ne_one : X ^ 23 ≠ 1 := by
  intro h
  have E := P23x1_eq
  have hne : wordLin (List.replicate 23 wx).flatten ≠ wordLin [] := E.2.2.2.2.2.1
  apply hne
  have : gw (List.replicate 23 wx).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  exact congrArg Subtype.val this

/-- `X ^ 2 ≠ 1` (kd-certified). -/
theorem X_sq_ne_one : X ^ 2 ≠ 1 := by
  intro h
  have E := P23x1_eq
  have hne : wordLin (List.replicate 2 wx).flatten ≠ wordLin [] := E.2.2.2.2.2.2
  apply hne
  have : gw (List.replicate 2 wx).flatten = gw [] := by
    rw [DihGlue.gw_flatten_replicate, gw_nil]; exact h
  exact congrArg Subtype.val this

/-- `X ^ 23` is conjugate to the 2B element `xGmat` (kd-certified). -/
theorem X_half_2B : IsConj xGmat (X ^ 23) := by
  have E := P23x1_eq
  have h : gw (wh ++ [Native.Gen.rho (true, 0, 0)] ++ whi) = gw (List.replicate 23 wx).flatten :=
    Subtype.ext E.2.2.1
  rw [DihGlue.gw_flatten_replicate] at h
  have hx : gw [Native.Gen.rho (true, 0, 0)] = xGmat := tG_eq_xGmat
  rw [gw_append, gw_append, hx] at h
  have hinv : gw (wh ++ whi) = gw [] := Subtype.ext E.2.2.2.1
  rw [gw_append, gw_nil] at hinv
  have hi : (gw whi)⁻¹ = gw wh := inv_eq_of_mul_eq_one_right hinv
  have hX : (X ^ 23) = gw whi * xGmat * gw wh := by
    unfold X; rw [mul_assoc]; exact h.symm
  refine isConj_iff.2 ⟨gw whi, ?_⟩
  rw [hX, ← hi]

end CFSG.Applications.LeanEval.Ore.Sporadic.MLoc.CgW.P23
