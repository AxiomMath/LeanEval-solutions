module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RationalAffineSeparation

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Separation product of rational data

Defines the product `rationalSeparationProduct` of the cross-differences `a_i M_j - a_j M_i`; a polynomial coprime to it is coprime to every `M_i` and to every difference, and its degree is bounded.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
variable {F ι : Type*} [Field F] [Fintype ι]

/-- A polynomial whose avoiding primes separate all selected rational shifts. -/
noncomputable def rationalSeparationProduct (s : Finset (ι × ι)) (a M : ι → F[X]) : F[X] :=
  (∏ i, M i) * ∏ ij ∈ s, (a ij.1*M ij.2-a ij.2*M ij.1)

/-- The separation product is nonzero when the denominators are nonzero and the cross-differences are nonzero. -/
theorem rationalSeparationProduct_ne_zero (s : Finset (ι × ι)) (a M : ι → F[X])
    (hM : ∀ i, M i≠0)
    (hdiff : ∀ ij∈s, a ij.1*M ij.2-a ij.2*M ij.1≠0) :
    rationalSeparationProduct s a M≠0 := by
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hM i)
  · exact Finset.prod_ne_zero_iff.mpr hdiff

/-- A polynomial not dividing the separation product divides no `M i` and no cross-difference. -/
theorem rationalSeparationProduct_avoid (s : Finset (ι × ι)) (a M : ι → F[X])
    {P : F[X]} (hP : ¬P∣rationalSeparationProduct s a M) :
    (∀ i, ¬P∣M i) ∧ ∀ ij∈s, ¬P∣a ij.1*M ij.2-a ij.2*M ij.1 := by
  constructor
  · intro i hi
    exact hP (dvd_mul_of_dvd_left (hi.trans (Finset.dvd_prod_of_mem M (Finset.mem_univ i))) _)
  · intro ij hij hi
    exact hP (dvd_mul_of_dvd_right (hi.trans
      (Finset.dvd_prod_of_mem (fun ij : ι × ι => a ij.1*M ij.2-a ij.2*M ij.1) hij)) _)

/-- The separation polynomial has degree linear in the affine degree bounds. -/
theorem natDegree_rationalSeparationProduct_le (s : Finset (ι × ι))
    (a M : ι → F[X]) (A H : ℝ) (d : ℕ)
    (ha : ∀ i, ((a i).natDegree : ℝ)≤ A*d)
    (hM : ∀ i, ((M i).natDegree : ℝ)≤ H*d) :
    ((rationalSeparationProduct s a M).natDegree : ℝ) ≤
      ((Fintype.card ι : ℝ)*H+(s.card : ℝ)*(A+H))*d := by
  have hm : ((∏ i, M i).natDegree : ℝ)≤(Fintype.card ι : ℝ)*H*d := by
    calc
      _ ≤ ∑ i, ((M i).natDegree : ℝ) := by exact_mod_cast natDegree_prod_le Finset.univ M
      _ ≤ ∑ _i : ι, H*d := Finset.sum_le_sum (fun i _ => hM i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have hx (ij : ι × ι) : ((a ij.1*M ij.2-a ij.2*M ij.1).natDegree : ℝ)≤(A+H)*d := by
    have h := natDegree_sub_le (a ij.1*M ij.2) (a ij.2*M ij.1)
    have h1 := natDegree_mul_le (p:=a ij.1) (q:=M ij.2)
    have h2 := natDegree_mul_le (p:=a ij.2) (q:=M ij.1)
    have hc : ((a ij.1*M ij.2-a ij.2*M ij.1).natDegree : ℝ) ≤
        max (((a ij.1).natDegree : ℝ)+(M ij.2).natDegree)
          (((a ij.2).natDegree : ℝ)+(M ij.1).natDegree) := by
      exact_mod_cast h.trans (max_le_max h1 h2)
    apply hc.trans
    apply max_le <;> nlinarith [ha ij.1,ha ij.2,hM ij.1,hM ij.2]
  have hs : ((∏ ij ∈ s, (a ij.1*M ij.2-a ij.2*M ij.1)).natDegree : ℝ)≤
      (s.card : ℝ)*(A+H)*d := by
    calc
      _ ≤ ∑ ij ∈ s, ((a ij.1*M ij.2-a ij.2*M ij.1).natDegree : ℝ) := by
        exact_mod_cast natDegree_prod_le s (fun ij : ι × ι => a ij.1*M ij.2-a ij.2*M ij.1)
      _ ≤ ∑ _ij ∈ s, (A+H)*d := Finset.sum_le_sum (fun ij _ => hx ij)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
  have h := natDegree_mul_le (p:=∏ i, M i)
    (q:=∏ ij ∈ s, (a ij.1*M ij.2-a ij.2*M ij.1))
  have hc : ((rationalSeparationProduct s a M).natDegree : ℝ)≤
      ((∏ i, M i).natDegree : ℝ)+(∏ ij ∈ s, (a ij.1*M ij.2-a ij.2*M ij.1)).natDegree := by
    exact_mod_cast h
  nlinarith

end ChowlaAndTwinPrimeOverFqT
