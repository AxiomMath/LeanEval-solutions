module

public import LeanEval.Ore.Sporadic.HNW.Hnc5
public import LeanEval.Ore.Sporadic.HNW.HncF_10a
public import LeanEval.Ore.Sporadic.HNW.HncF_10c
public import LeanEval.Ore.Sporadic.HNW.HncF_10d
public import LeanEval.Ore.Sporadic.HNW.HncF_10e
public import LeanEval.Ore.Sporadic.HNW.HncF_10g
public import LeanEval.Ore.Sporadic.HNW.HncF_10h
public import LeanEval.Ore.Sporadic.HNW.HncF_20a
public import LeanEval.Ore.Sporadic.HNW.HncF_20b
public import LeanEval.Ore.Sporadic.HNW.HncF_20d
public import LeanEval.Ore.Sporadic.HNW.HncF_20e

/-!
# HN: the mixed-centraliser cross pairs `10x`/`20x`, separated by their fixed points on `Ω₂`

`Fix_{Ω₂}(r)`: `10a: 26`, `10c: 10`, `10d, 10e: 0`, `10g, 10h: 5`, `20a, 20b: 6`, `20d, 20e: 0`
(`FixKit.fixOKP` kernel checks, 1 539 000 lanes).  Conjugate elements have equally many fixed points
(`Hnc5.hnc_fix`).
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

theorem hnc_10a_10c' : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨22, by norm_num⟩) := by
  unfold repP
  rw [repW_10a, repW_10c]
  exact hnc_fix fix_10a fix_10c (by norm_num)

theorem hnc_10a_10d' : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨23, by norm_num⟩) := by
  unfold repP
  rw [repW_10a, repW_10d]
  exact hnc_fix fix_10a fix_10d (by norm_num)

theorem hnc_10a_10e' : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨24, by norm_num⟩) := by
  unfold repP
  rw [repW_10a, repW_10e]
  exact hnc_fix fix_10a fix_10e (by norm_num)

theorem hnc_10a_10g' : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  unfold repP
  rw [repW_10a, repW_10g]
  exact hnc_fix fix_10a fix_10g (by norm_num)

theorem hnc_10a_10h' : ¬ IsConj (repP ⟨20, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  unfold repP
  rw [repW_10a, repW_10h]
  exact hnc_fix fix_10a fix_10h (by norm_num)

theorem hnc_10c_10d' : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨23, by norm_num⟩) := by
  unfold repP
  rw [repW_10c, repW_10d]
  exact hnc_fix fix_10c fix_10d (by norm_num)

theorem hnc_10c_10e' : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨24, by norm_num⟩) := by
  unfold repP
  rw [repW_10c, repW_10e]
  exact hnc_fix fix_10c fix_10e (by norm_num)

theorem hnc_10c_10g' : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  unfold repP
  rw [repW_10c, repW_10g]
  exact hnc_fix fix_10c fix_10g (by norm_num)

theorem hnc_10c_10h' : ¬ IsConj (repP ⟨22, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  unfold repP
  rw [repW_10c, repW_10h]
  exact hnc_fix fix_10c fix_10h (by norm_num)

theorem hnc_10d_10g' : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  unfold repP
  rw [repW_10d, repW_10g]
  exact hnc_fix fix_10d fix_10g (by norm_num)

theorem hnc_10d_10h' : ¬ IsConj (repP ⟨23, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  unfold repP
  rw [repW_10d, repW_10h]
  exact hnc_fix fix_10d fix_10h (by norm_num)

theorem hnc_10e_10g' : ¬ IsConj (repP ⟨24, by norm_num⟩) (repP ⟨26, by norm_num⟩) := by
  unfold repP
  rw [repW_10e, repW_10g]
  exact hnc_fix fix_10e fix_10g (by norm_num)

theorem hnc_10e_10h' : ¬ IsConj (repP ⟨24, by norm_num⟩) (repP ⟨27, by norm_num⟩) := by
  unfold repP
  rw [repW_10e, repW_10h]
  exact hnc_fix fix_10e fix_10h (by norm_num)

theorem hnc_20a_20d' : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨41, by norm_num⟩) := by
  unfold repP
  rw [repW_20a, repW_20d]
  exact hnc_fix fix_20a fix_20d (by norm_num)

theorem hnc_20a_20e' : ¬ IsConj (repP ⟨38, by norm_num⟩) (repP ⟨42, by norm_num⟩) := by
  unfold repP
  rw [repW_20a, repW_20e]
  exact hnc_fix fix_20a fix_20e (by norm_num)

theorem hnc_20b_20d' : ¬ IsConj (repP ⟨39, by norm_num⟩) (repP ⟨41, by norm_num⟩) := by
  unfold repP
  rw [repW_20b, repW_20d]
  exact hnc_fix fix_20b fix_20d (by norm_num)

theorem hnc_20b_20e' : ¬ IsConj (repP ⟨39, by norm_num⟩) (repP ⟨42, by norm_num⟩) := by
  unfold repP
  rw [repW_20b, repW_20e]
  exact hnc_fix fix_20b fix_20e (by norm_num)

end CFSG.LeanEval.Ore.HNW
