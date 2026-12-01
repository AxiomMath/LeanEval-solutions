module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.NielsenPairMoves
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The length-two base case for constructive rank-two Nielsen reduction. -/

namespace Submission.NielsenShortPair

open Submission.NielsenPairMoves
open scoped commutatorElement

noncomputable section

abbrev F := FreeGroup (Fin 2)
def generatorA : F := FreeGroup.of 0
def generatorB : F := FreeGroup.of 1

def signedGenerator {X : Type*} (i : X) (positive : Bool) : FreeGroup X :=
  if positive then FreeGroup.of i else (FreeGroup.of i)⁻¹

theorem exists_signedGenerator_of_norm_one {X : Type*} [DecidableEq X]
    (x : FreeGroup X) (h : FreeGroup.norm x = 1) :
    ∃ i b, x = signedGenerator i b := by
  obtain ⟨⟨i, b⟩, hw⟩ := List.length_eq_one_iff.mp h
  refine ⟨i, b, ?_⟩
  rw [← FreeGroup.mk_toWord (x := x), hw]
  cases b <;> rfl

theorem invert_right {G : Type*} [Group G] (x y : G) :
    NielsenEquivalent (x, y) (x, y⁻¹) :=
  (NielsenEquivalent.swap x y).trans
    ((NielsenEquivalent.invert y x).trans (NielsenEquivalent.swap y⁻¹ x))

/-- Distinct letters with arbitrary signs form an elementary Nielsen basis. -/
theorem signed_pair_nielsen (i j : Fin 2) (hne : i ≠ j) (b c : Bool) :
    NielsenEquivalent (generatorA, generatorB) (signedGenerator i b, signedGenerator j c) := by
  have hbase : NielsenEquivalent (generatorA, generatorB) (FreeGroup.of i, FreeGroup.of j) := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact NielsenEquivalent.refl _
    · exact NielsenEquivalent.swap generatorA generatorB
    · exact (hne rfl).elim
  cases b <;> cases c
  · exact hbase.trans ((NielsenEquivalent.invert _ _).trans (invert_right _ _))
  · exact hbase.trans (NielsenEquivalent.invert _ _)
  · exact hbase.trans (invert_right _ _)
  · exact hbase

/-- Every noncommuting pair of total reduced-word length at most two is
obtained from the fixed free basis by elementary Nielsen moves. -/
theorem short_pair_nielsen (x y : F)
    (hlen : FreeGroup.norm x + FreeGroup.norm y ≤ 2)
    (hnoncomm : ⁅x, y⁆ ≠ 1) :
    NielsenEquivalent (generatorA, generatorB) (x, y) := by
  have hx : FreeGroup.norm x ≠ 0 := by
    intro hx
    have hx' := FreeGroup.norm_eq_zero.mp hx
    subst x
    exact hnoncomm (by simp)
  have hy : FreeGroup.norm y ≠ 0 := by
    intro hy
    have hy' := FreeGroup.norm_eq_zero.mp hy
    subst y
    exact hnoncomm (by simp)
  obtain ⟨i, b, rfl⟩ := exists_signedGenerator_of_norm_one x (by omega)
  obtain ⟨j, c, rfl⟩ := exists_signedGenerator_of_norm_one y (by omega)
  have hij : i ≠ j := by
    intro hij
    subst j
    cases b <;> cases c <;> simp [signedGenerator, commutatorElement_def] at hnoncomm
  exact signed_pair_nielsen i j hij b c

theorem standardPair_generates : generatedPair (generatorA, generatorB) = ⊤ := by
  have hrange : Set.range (FreeGroup.of : Fin 2 → F) = {generatorA, generatorB} := by
    ext x
    simp [Set.mem_range, Fin.exists_fin_two, generatorA, generatorB, eq_comm]
  rw [generatedPair, ← hrange, FreeGroup.closure_range_of]

/-- The short-pair base case gives actual generation, as well as the
unoriented boundary commutator class. -/
theorem short_pair_generates_and_boundary (x y : F)
    (hlen : FreeGroup.norm x + FreeGroup.norm y ≤ 2)
    (hnoncomm : ⁅x, y⁆ ≠ 1) :
    Subgroup.closure ({x, y} : Set F) = ⊤ ∧
      UnorientedConj ⁅x, y⁆ ⁅generatorA, generatorB⁆ := by
  have h := short_pair_nielsen x y hlen hnoncomm
  exact ⟨h.generatedPair_eq.symm.trans standardPair_generates, h.commutator.symm⟩

end

end Submission.NielsenShortPair
