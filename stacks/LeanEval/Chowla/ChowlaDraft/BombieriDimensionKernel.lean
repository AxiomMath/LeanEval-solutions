module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Genus.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Bombieri's construction: dimension count

Riemann's inequality together with an elementary upper dimension bound produces a nonzero coefficient matrix relation (`exists_bombieri_matrix_relation`) in Bombieri's auxiliary construction.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open FunctionField FunctionField.Chart
open scoped Polynomial RatFunc BigOperators
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]

/-- Riemann's inequality and the elementary upper dimension bound produce a nonzero matrix relation in Bombieri's construction. -/
theorem exists_bombieri_matrix_relation
    (P : PlaceA k K) (hP : placeDegree k K P=1) (r : ℕ)
    (hr : (genus k K+2)^2< r) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : Module.Basis ι k (RRspace k K (Finsupp.single P ((r : ℤ)+2*genus k K))))
    (h : Module.Basis κ k (RRspace k K (Finsupp.single P ((r : ℤ)-1)))) :
    ∃ c : ι → κ → k, (∃ i j, c i j≠0) ∧
      (∑ i, (f i : K)*(∑ j, c i j • (h j : K)^r))=0 := by
  classical
  let g : ℤ := genus k K
  let a : ℤ := r+2*g
  let b : ℤ := r-1
  have hg : 0≤ g := Int.natCast_nonneg _
  have hr' : (g+2)^2<(r : ℤ) := by dsimp [g]; exact_mod_cast hr
  have hr0 : (1 : ℤ)≤ r := by nlinarith
  have ea := riemann_ineq k K (Finsupp.single P a)
  have eb := riemann_ineq k K (Finsupp.single P b)
  have hpole : 0≤ a+(r : ℤ)*b := by dsimp [a,b]; nlinarith
  have hpos : (0 : DivisorA k K)≤ Finsupp.single P (a+(r : ℤ)*b) := by
    intro v
    by_cases hv : v=P
    · subst v; simpa using hpole
    · simp [Finsupp.single_eq_of_ne hv]
  have ew := ell_le_nonneg k K hpos
  simp only [deg_single,hP,Int.natCast_one,mul_one] at ea eb ew
  have eι : (r : ℤ)+g+1≤(Fintype.card ι : ℤ) := by
    change (Module.finrank k (RRspace k K (Finsupp.single P a)) : ℤ)≥_ at ea
    rw [Module.finrank_eq_card_basis f] at ea
    dsimp [a] at ea
    omega
  have eκ : (r : ℤ)-g≤(Fintype.card κ : ℤ) := by
    change (Module.finrank k (RRspace k K (Finsupp.single P b)) : ℤ)≥_ at eb
    rw [Module.finrank_eq_card_basis h] at eb
    dsimp [b] at eb
    omega
  let W := RRspace k K (Finsupp.single P (a+(r : ℤ)*b))
  let w (ij : ι×κ) : W :=
    ⟨(f ij.1 : K)*(h ij.2 : K)^r, by
      have hm := memRRspace.mul_mem (k := k) (K := K) (f ij.1).property
        (memRRspace.pow_mem (k := k) (K := K) (h ij.2).property r)
      change memRRspace k K (Finsupp.single P (a+(r : ℤ)*b)) _
      simpa only [a,b,g,Finsupp.smul_single,nsmul_eq_mul,←Finsupp.single_add] using hm⟩
  have hdim : Module.finrank k W< Fintype.card (ι×κ) := by
    rw [Fintype.card_prod]
    have ew' : (Module.finrank k W : ℤ)≤(r : ℤ)^2+2*g+1 := by
      change (Module.finrank k W : ℤ)≤ a+(r : ℤ)*b+1 at ew
      dsimp [a,b] at ew
      nlinarith
    apply Int.ofNat_lt.mp
    rw [Int.natCast_mul]
    have hrg : 0≤(r : ℤ)-g := by nlinarith [sq_nonneg g]
    have hprod := mul_le_mul eι eκ hrg (Int.natCast_nonneg (Fintype.card ι))
    nlinarith
  have hnot : ¬LinearIndependent k w := fun hw =>
    (not_le_of_gt hdim) hw.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨c,hc,ij,hij⟩ := hnot
  refine ⟨fun i j => c (i,j),⟨ij.1,ij.2,hij⟩,?_⟩
  have hc' := congrArg W.subtype hc
  simp only [map_sum,map_smul,map_zero] at hc'
  change (∑ ij, c ij • ((f ij.1 : K)*(h ij.2 : K)^r))=0 at hc'
  simpa only [Fintype.sum_prod_type,Finset.mul_sum,mul_smul_comm] using hc'
end
end ChowlaAndTwinPrimeOverFqT
