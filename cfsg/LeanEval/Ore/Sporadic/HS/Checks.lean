module

public import LeanEval.Ore.Sporadic.HS.CheckLets
public import LeanEval.Ore.Sporadic.HS.CheckSmall
public import LeanEval.Ore.Sporadic.HS.TC0_0
public import LeanEval.Ore.Sporadic.HS.TC0_1
public import LeanEval.Ore.Sporadic.HS.TC0_2
public import LeanEval.Ore.Sporadic.HS.TC0_3
public import LeanEval.Ore.Sporadic.HS.TC0_4
public import LeanEval.Ore.Sporadic.HS.TC0_5
public import LeanEval.Ore.Sporadic.HS.TC0_6
public import LeanEval.Ore.Sporadic.HS.TC0_7
public import LeanEval.Ore.Sporadic.HS.TC1_0
public import LeanEval.Ore.Sporadic.HS.TC1_1
public import LeanEval.Ore.Sporadic.HS.TC2_0

/-! # Certificate chunk for Higman–Sims group HS

One slice of the kernel-checked certificate used in the Ore argument for Higman–Sims group HS (every element is a commutator, via class-partition / pair-covering data checked by `decide +kernel`; see the group's top-level file and BLUEPRINT.md). This file proves `valid0`, `valid1`, `valid2`, `chainChecks`: boolean checks of a fixed range of the generated certificate data; the split into small files keeps each kernel evaluation within memory/time limits. The file is machine generated: no hand-written mathematics.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.LeanEval.Ore.Class

theorem valid0 : ∀ e ∈ ELS0, ValidTE e := by
  refine tree_valid LETLIT ELS0 PAR0 LAB0 LETLIT_valid' (TE.beq_eq.1 z0) ?_
  intro k hk0 hk1
  rw [len0] at hk1
  have : (1 ≤ k ∧ k < 139) ∨ (139 ≤ k ∧ k < 277) ∨ (277 ≤ k ∧ k < 415) ∨ (415 ≤ k ∧ k < 553) ∨ (553 ≤ k ∧ k < 691) ∨ (691 ≤ k ∧ k < 829) ∨ (829 ≤ k ∧ k < 967) ∨ (967 ≤ k ∧ k < 1100) := by omega
  rcases this with h | h | h | h | h | h | h | h
  · exact treeRange_spec tc0_0 h.1 (by omega)
  · exact treeRange_spec tc0_1 h.1 (by omega)
  · exact treeRange_spec tc0_2 h.1 (by omega)
  · exact treeRange_spec tc0_3 h.1 (by omega)
  · exact treeRange_spec tc0_4 h.1 (by omega)
  · exact treeRange_spec tc0_5 h.1 (by omega)
  · exact treeRange_spec tc0_6 h.1 (by omega)
  · exact treeRange_spec tc0_7 h.1 (by omega)

theorem valid1 : ∀ e ∈ ELS1, ValidTE e := by
  refine tree_valid LETLIT ELS1 PAR1 LAB1 LETLIT_valid' (TE.beq_eq.1 z1) ?_
  intro k hk0 hk1
  rw [len1] at hk1
  have : (1 ≤ k ∧ k < 141) ∨ (141 ≤ k ∧ k < 280) := by omega
  rcases this with h | h
  · exact treeRange_spec tc1_0 h.1 (by omega)
  · exact treeRange_spec tc1_1 h.1 (by omega)

theorem valid2 : ∀ e ∈ ELS2, ValidTE e := by
  refine tree_valid LETLIT ELS2 PAR2 LAB2 LETLIT_valid' (TE.beq_eq.1 z2) ?_
  intro k hk0 hk1
  rw [len2] at hk1
  have : (1 ≤ k ∧ k < 144) := by omega
  exact treeRange_spec tc2_0 this.1 (by omega)

theorem chainChecks : ChainChecks where
  valid := by
    intro j hj e he
    match j, hj with
    | 0, _ => exact valid0 e he
    | 1, _ => exact valid1 e he
    | 2, _ => exact valid2 e he
  fix := by
    intro j hj e he i hi
    match j, hj with
    | 0, _ => omega
    | 1, _ =>
      have := (List.all_eq_true.1 fix1) e he
      have h0 : i = 0 := by omega
      subst h0
      simpa using this
    | 2, _ =>
      have := (List.all_eq_true.1 fix2) e he
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact this.1
      · exact this.2
  nodup := by
    intro j hj
    match j, hj with
    | 0, _ => exact nd0
    | 1, _ => exact nd1
    | 2, _ => exact nd2
  len := by
    have h : (ELS 0).length * (ELS 1).length * (ELS 2).length = 1100 * 280 * 144 := by
      rw [show ELS 0 = ELS0 from rfl, show ELS 1 = ELS1 from rfl, show ELS 2 = ELS2 from rfl,
        len0, len1, len2]
    rw [h]

end CFSG.LeanEval.Ore.HS
