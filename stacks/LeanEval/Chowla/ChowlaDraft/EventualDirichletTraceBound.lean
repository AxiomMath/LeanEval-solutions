import Mathlib
import LeanEval.Chowla.ChowlaDraft.DirichletExtensionTraceReduction
import LeanEval.Chowla.ChowlaDraft.DirichletTraceRootNorm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Eventual bounds at positive multiples suffice for actual Dirichlet inverse-root bounds. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section

/-- A finite exceptional prefix can be absorbed into a geometric-bound constant when R>0. -/
theorem exists_uniform_positive_geometric_bound_of_eventual (u : ℕ → ℂ) (k : ℕ)
    {R : ℝ} (hR : 0 < R)
    (heventual : ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → 0 < n → ‖u n‖ ≤ B*R^(k*n)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∀ n : ℕ, 0 < n → ‖u n‖ ≤ B'*R^(k*n) := by
  obtain ⟨B,hB,N,hbound⟩ := heventual
  let D : ℝ := ∑ n ∈ Finset.range N, ‖u n‖/R^(k*n)
  refine ⟨max B D,hB.trans (le_max_left _ _),?_⟩
  intro n hn
  by_cases hN : N ≤ n
  · exact (hbound n hN hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left B D) (pow_nonneg hR.le _))
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hN)
    have hterm : ‖u n‖/R^(k*n) ≤ D :=
      Finset.single_le_sum (fun i _ => div_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) hmem
    exact (div_le_iff₀ (pow_pos hR _)).mp (hterm.trans (le_max_right B D))

/-- Eventual bounds on a fixed positive multiple subsequence bound every root, with multiplicities. -/
theorem norm_le_of_eventual_power_sum_multiples_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (hpower : ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ‖∑ i, α i^(k*n)‖ ≤ B*R^(k*n)) :
    ∀ i, ‖α i‖ ≤ R := by
  obtain ⟨B,hB,hbound⟩ := exists_uniform_positive_geometric_bound_of_eventual
    (fun n => ∑ i, α i^(k*n)) k hR hpower
  exact norm_le_of_power_sum_multiples_bound α hk hB hR.le hbound

variable {F : Type*} [Field F] [Finite F]

/-- Actual von Mangoldt traces need be bounded only eventually at positive multiples. -/
theorem polynomialDirichlet_inverse_root_norm_of_eventual_vonMangoldt_multiples_bound
    {C : F[X]} (hC : C.Monic) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (htrace : ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
      ‖∑' f : MonicDegree F (k*n), (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
        B*R^(k*n)) :
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R := by
  obtain ⟨B,hB,hbound⟩ := exists_uniform_positive_geometric_bound_of_eventual
    (fun n => ∑' f : MonicDegree F (k*n),
      (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)) k hR htrace
  exact polynomialDirichlet_inverse_root_norm_of_vonMangoldt_multiples_bound hC hχ hk hB hR.le hbound

variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Eventual canonical-extension traces of literal norm polynomials bound actual inverse roots. -/
theorem polynomialDirichlet_inverse_root_norm_of_eventual_normTrace_bound
    {C : F[X]} (hC : C.Monic) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    (htrace : ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hn : 0 < n,
      letI : NeZero (k*n) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hn)⟩
      ‖∑' x : FiniteField.Extension F p (k*n),
        χ (AdjoinRoot.mk C (normLinearPolynomial F (FiniteField.Extension F p (k*n)) x))‖ ≤
          B*R^(k*n)) :
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R := by
  obtain ⟨B,hB,N,hbound⟩ := htrace
  apply polynomialDirichlet_inverse_root_norm_of_eventual_vonMangoldt_multiples_bound hC hχ hk hR
  refine ⟨B,hB,N,?_⟩
  intro n hN hn
  let : NeZero (k*n) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hn)⟩
  have h := hbound n hN hn
  rw [finiteExtension_normLinearPolynomial_dirichlet_trace,
    FiniteField.finrank_extension] at h
  exact h

/-- The eventual geometric trace input, with constants and exceptional prefix depending on C and χ.
This proposition is only an interface; it does not assert a point-count or RH estimate. -/
def PolynomialDirichletEventualNormTraceBound : Prop :=
  ∀ C : F[X], C.Monic → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ ≠ 1 →
    ∃ B : ℝ, 0 ≤ B ∧ ∃ k : ℕ, ∃ hk : 0 < k, ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ hn : 0 < n,
        letI : NeZero (k*n) := ⟨Nat.ne_of_gt (Nat.mul_pos hk hn)⟩
        ‖∑' x : FiniteField.Extension F p (k*n),
          χ (AdjoinRoot.mk C (normLinearPolynomial F (FiniteField.Extension F p (k*n)) x))‖ ≤
            B*((Nat.card F : ℝ)^((1 : ℝ)/2))^(k*n)

/-- Dirichlet inverse-root bounds are equivalent to eventual norm-polynomial trace bounds.
Neither side is asserted without the other as a hypothesis. -/
theorem polynomialDirichletRootNormBound_iff_eventualNormTraceBound :
    PolynomialDirichletRootNormBound F ↔ PolynomialDirichletEventualNormTraceBound (F := F) p := by
  constructor
  · intro hroot C hC χ hχ
    refine ⟨(C.natDegree-1 : ℕ),Nat.cast_nonneg _,1,by omega,0,?_⟩
    intro n _ hn
    let : NeZero (1*n) := ⟨by omega⟩
    rw [finiteExtension_normLinearPolynomial_dirichlet_trace,FiniteField.finrank_extension]
    exact polynomialDirichlet_vonMangoldt_bound_of_inverse_root_norm hC hχ
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hroot C hC χ hχ) _ (by omega)
  · intro htrace C hC χ hχ
    obtain ⟨B,hB,k,hk,N,hbound⟩ := htrace C hC χ hχ
    apply polynomialDirichlet_inverse_root_norm_of_eventual_normTrace_bound p hC hχ hk
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _)
    exact ⟨B,hB,N,hbound⟩

end
end ChowlaAndTwinPrimeOverFqT
