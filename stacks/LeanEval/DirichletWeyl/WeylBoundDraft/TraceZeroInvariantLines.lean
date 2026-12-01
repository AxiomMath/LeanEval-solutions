module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryTraceZero
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TraceZeroInvariantLines
open Matrix OnePoint
open scoped LinearAlgebra.Projectivization
variable {K : Type*} [Field K]

/-- Genuine one-dimensional vector subspaces. -/
abbrev Line (K : Type*) [Field K] := {L : Submodule K (Fin 2→K) // Module.finrank K L=1}

/-- The usual projective chart, with finite vector (r,1) and infinite vector (1,0). -/
def chart : OnePoint K ≃ Line K := by
  classical
  exact (OnePoint.equivProjectivization K).trans (Projectivization.equivSubmodule K (Fin 2→K))

lemma chart_infty : (chart (∞ : OnePoint K)).val=K ∙ (![1,0] : Fin 2→K) := rfl

lemma chart_coe (r : K) : (chart (r : OnePoint K)).val=K ∙ (![r,1] : Fin 2→K) := rfl

/-- Invariance means actual matrix multiplication preserves every vector in the subspace. -/
def Invariant (v : Fin 3→K) (L : Line K) : Prop :=
  ∀ w∈L.val,TernaryTraceZero.matrix v *ᵥ w∈L.val

lemma mem_infty (w : Fin 2→K) : w∈(chart (∞ : OnePoint K)).val ↔ w 1=0 := by
  rw [chart_infty,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    simp
  · intro h
    refine ⟨w 0,?_⟩
    ext i
    fin_cases i <;> simp [h]

lemma mem_coe (r : K) (w : Fin 2→K) : w∈(chart (r : OnePoint K)).val ↔ w 0=r*w 1 := by
  rw [chart_coe,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    simp [mul_comm]
  · intro h
    refine ⟨w 1,?_⟩
    ext i
    fin_cases i <;> simp [h,mul_comm]

lemma invariant_infty (v : Fin 3→K) : Invariant v (chart (∞ : OnePoint K)) ↔ v 2=0 := by
  constructor
  · intro h
    have hx:= (mem_infty _).mp (h ![1,0] ((mem_infty _).mpr (by simp)))
    simpa [TernaryTraceZero.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply] using hx
  · intro hc w hw
    rw [mem_infty] at hw ⊢
    simp only [TernaryTraceZero.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,hc,hw,
      zero_mul,mul_zero,add_zero]

lemma invariant_coe (v : Fin 3→K) (r : K) :
    Invariant v (chart (r : OnePoint K)) ↔ v 2*r^2-2*v 0*r-v 1=0 := by
  constructor
  · intro h
    have hx:=(mem_coe r _).mp (h ![r,1] ((mem_coe r _).mpr (by simp)))
    simp only [TernaryTraceZero.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_one] at hx
    linear_combination -hx
  · intro h w hw
    rw [mem_coe] at hw ⊢
    simp only [TernaryTraceZero.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [hw]
    linear_combination -(w 1)*h

lemma invariant_zero (L : Line K) : Invariant (0 : Fin 3→K) L := by
  intro w hw
  convert L.val.zero_mem using 1
  ext i
  fin_cases i <;>
    simp [TernaryTraceZero.matrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.of_apply]

end DirichletWeylBound.TraceZeroInvariantLines
