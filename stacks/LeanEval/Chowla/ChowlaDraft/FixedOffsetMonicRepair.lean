import Mathlib
import LeanEval.Chowla.ChowlaDraft.AffineResidueRepair

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A bounded arbitrary offset can be made monic by one fixed quotient translation. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
variable {F : Type*} [Field F]

/-- The common monomial dominates every bounded offset, including zero and nonmonic ones. -/
theorem fixedOffsetRepair_monic_natDegree (a : F[X]) {M : F[X]} (hM : M.Monic)
    {J : ℕ} (ha : a.natDegree≤ J) :
    (a+X^(J+1)*M).Monic ∧ (a+X^(J+1)*M).natDegree=J+1+M.natDegree := by
  have hm : (X^(J+1)*M).Monic := (monic_X_pow _).mul hM
  have hdeg : (X^(J+1)*M).natDegree=J+1+M.natDegree := by
    rw [natDegree_mul (monic_X_pow _).ne_zero hM.ne_zero,natDegree_X_pow]
  have hlt : a.degree<(X^(J+1)*M).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hdeg]
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (show a.natDegree< J+1+M.natDegree by omega)
  exact ⟨hm.add_of_right hlt,(natDegree_add_eq_right_of_degree_lt hlt).trans hdeg⟩

/-- Repairing the offset preserves its coprimality with the multiplier. -/
theorem isCoprime_fixedOffsetRepair_iff (a M : F[X]) (N : ℕ) :
    IsCoprime M (a+X^N*M) ↔ IsCoprime M a :=
  IsCoprime.add_mul_right_right_iff

/-- A common quotient translation preserves rational distinctness exactly. -/
theorem fixedOffsetRepair_cross (a M b N S : F[X]) :
    (a+S*M)*N-(b+S*N)*M=a*N-b*M := by ring

variable {ι R : Type*} [AddCommMonoid R] [TopologicalSpace R]

/-- Any weight on the affine family is invariant under a short common quotient translation. -/
theorem tsum_affine_family_fixedOffsetRepair (a M : ι → F[X])
    (W : (ι → F[X]) → R) {N d : ℕ} (hNd : N< d) :
    (∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d}, W (fun i => a i+f.val*M i)) =
      ∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        W (fun i => (a i+X^N*M i)+f.val*M i) := by
  calc
    _ = ∑' f : {f : F[X] // f.Monic ∧ f.natDegree=d},
        W (fun i => (a i+X^N*M i)+(f.val-X^N)*M i) := by
      apply tsum_congr
      intro f
      congr 1
      funext i
      ring
    _ = _ := by
      simpa only [monicDegreeSubXPowEquiv_apply] using
        (monicDegreeSubXPowEquiv (F:=F) N d hNd).tsum_eq
          (fun f => W (fun i => (a i+X^N*M i)+f.val*M i))

end ChowlaAndTwinPrimeOverFqT
