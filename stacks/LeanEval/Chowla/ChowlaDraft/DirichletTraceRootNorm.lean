import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletPowerSums
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletRHBridge
import LeanEval.Chowla.ChowlaDraft.RootNormFromPowerSums

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Dirichlet inverse-root norms from von Mangoldt traces

Bounds on the von Mangoldt traces of a Dirichlet L-function (`PolynomialDirichletVonMangoldtBound`) are equivalent to bounds on the norms of its inverse roots, including from a positive subsequence of multiples (Riemann hypothesis for Dirichlet L-functions over `F[X]`).
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- Actual L-root norm extraction from the exact arithmetic traces and a supplied exponential
bound: if the von Mangoldt traces of `χ` are at most `B*R^n`, every inverse root of the
Dirichlet polynomial has norm at most `R`. -/
theorem polynomialDirichlet_inverse_root_norm_of_vonMangoldt_bound {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) {B R : ℝ} (hB : 0≤ B) (hR : 0≤ R)
    (htrace : ∀ n : ℕ, 0< n →
      ‖∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤ B*R^n) :
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖≤ R := by
  let t := (polynomialDirichletPolynomial C χ).roots.toList
  have hpower (n : ℕ) (hn : 0< n) :
      (∑ i : Fin t.length, ((t.get i)⁻¹)^n) =
        -∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
    rw [←List.sum_ofFn]
    change (List.ofFn ((fun z : ℂ => (z⁻¹)^n) ∘ t.get)).sum = _
    rw [←List.map_ofFn,List.ofFn_get]
    change (Multiset.map (fun z => (z⁻¹)^n) (t : Multiset ℂ)).sum = _
    simpa only [t,Multiset.coe_toList] using polynomialDirichlet_inverse_root_power_sum hC hχ n hn
  have hnorm : ∀ i : Fin t.length, ‖(t.get i)⁻¹‖≤ R :=
    norm_le_of_power_sum_bound_pos (fun i : Fin t.length => (t.get i)⁻¹) hB hR (by
      intro n hn
      rw [hpower n hn,norm_neg]
      exact htrace n hn)
  intro z hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hz)
  exact hi ▸ hnorm i

/-- A fixed positive subsequence of power sums suffices, allowing extension degrees
that are all multiples of a chosen constant-field degree. -/
theorem norm_le_of_power_sum_multiples_bound {ι : Type*} [Fintype ι]
    (α : ι → ℂ) {k : ℕ} (hk : 0 < k) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hpower : ∀ n : ℕ, 0 < n → ‖∑ i, α i^(k*n)‖ ≤ B*R^(k*n)) :
    ∀ i, ‖α i‖ ≤ R := by
  have h := norm_le_of_power_sum_bound_pos (fun i => α i^k) hB (pow_nonneg hR k) (by
    intro n hn
    simpa only [←pow_mul] using hpower n hn)
  intro i
  have hi := h i
  rw [norm_pow] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR (Nat.ne_of_gt hk)).mp hi

/-- Actual Dirichlet inverse-root norms follow from positive traces at multiples of any
fixed positive degree. This includes bounds proved only over square-cardinality extensions. -/
theorem polynomialDirichlet_inverse_root_norm_of_vonMangoldt_multiples_bound
    {C : F[X]} (hC : C.Monic) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    {k : ℕ} (hk : 0 < k) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (htrace : ∀ n : ℕ, 0 < n →
      ‖∑' f : MonicDegree F (k*n), (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
        B*R^(k*n)) :
    ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R := by
  let t := (polynomialDirichletPolynomial C χ).roots.toList
  have hpower (n : ℕ) (hn : 0 < n) :
      (∑ i : Fin t.length, ((t.get i)⁻¹)^(k*n)) =
        -∑' f : MonicDegree F (k*n), (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
    rw [←List.sum_ofFn]
    change (List.ofFn ((fun z : ℂ => (z⁻¹)^(k*n)) ∘ t.get)).sum = _
    rw [←List.map_ofFn,List.ofFn_get]
    change (Multiset.map (fun z => (z⁻¹)^(k*n)) (t : Multiset ℂ)).sum = _
    simpa only [t,Multiset.coe_toList] using
      polynomialDirichlet_inverse_root_power_sum hC hχ (k*n) (Nat.mul_pos hk hn)
  have hnorm := norm_le_of_power_sum_multiples_bound
    (fun i : Fin t.length => (t.get i)⁻¹) hk hB hR (by
      intro n hn
      rw [hpower n hn,norm_neg]
      exact htrace n hn)
  intro z hz
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Multiset.mem_toList.mpr hz)
  exact hi ▸ hnorm i

/-- Bounds on the actual inverse roots imply a sharp positive von Mangoldt trace bound. -/
theorem polynomialDirichlet_vonMangoldt_bound_of_inverse_root_norm {C : F[X]}
    (hC : C.Monic) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    {R : ℝ} (hR : 0 ≤ R)
    (hroot : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R)
    (n : ℕ) (hn : 0 < n) :
    ‖∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
      (C.natDegree - 1 : ℕ) * R^n := by
  obtain ⟨r,hr,α,hfac,hroots,htrace⟩ := exists_polynomialDirichlet_root_power_sums hC hχ
  have hb (i : Fin r) : ‖α i‖ ≤ R := by
    obtain ⟨z,hz,he⟩ := hroots i
    rw [he]
    exact hroot z hz
  calc
    _ = ‖∑ i, α i^n‖ := by rw [htrace n hn,norm_neg]
    _ ≤ ∑ _i : Fin r, R^n := norm_sum_le_of_le _ (fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb i) _)
    _ = (r : ℝ) * R^n := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (pow_nonneg hR _)

/-- Uniformity in the positive power is the precise trace input needed for Dirichlet RH.
The constant may depend on the modulus and character; this definition does not assert it exists. -/
def PolynomialDirichletVonMangoldtBound (F : Type*) [Field F] [Finite F] : Prop :=
  ∀ C : F[X], C.Monic → ∀ χ : MulChar (AdjoinRoot C) ℂ, χ ≠ 1 →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n →
      ‖∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)‖ ≤
        B*((Nat.card F : ℝ)^((1 : ℝ)/2))^n

/-- Actual Dirichlet RH is equivalent to bounded positive von Mangoldt traces.
Neither side of this equivalence is assumed proved. -/
theorem polynomialDirichletRootNormBound_iff_vonMangoldtBound :
    PolynomialDirichletRootNormBound F ↔ PolynomialDirichletVonMangoldtBound F := by
  constructor
  · intro hroot C hC χ hχ
    refine ⟨(C.natDegree - 1 : ℕ), Nat.cast_nonneg _, ?_⟩
    intro n hn
    exact polynomialDirichlet_vonMangoldt_bound_of_inverse_root_norm hC hχ
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hroot C hC χ hχ) n hn
  · intro htrace C hC χ hχ
    obtain ⟨B,hB,hbound⟩ := htrace C hC χ hχ
    exact polynomialDirichlet_inverse_root_norm_of_vonMangoldt_bound hC hχ hB
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbound

end
end ChowlaAndTwinPrimeOverFqT
