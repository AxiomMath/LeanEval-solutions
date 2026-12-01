import Mathlib
import LeanEval.Chowla.ChowlaDraft.ShiftNormalization
import LeanEval.Chowla.ChowlaDraft.SimplePoleDerivative

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A common multiple of the modulus makes residue numerators monic without changing
coprimality or pairwise rational derivatives. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F]

/-- A sufficiently high common multiple of a monic modulus makes all residue numerators
monic, of the same degree. The index type may be empty. -/
theorem exists_common_monic_residue_shift {ι : Type*} [Finite ι]
    (h : ι → F[X]) (z : F[X]) {P : F[X]} (hP : P.Monic) :
    ∃ N : ℕ, ∀ i, (h i + z + P * X ^ N).Monic ∧
      (h i + z + P * X ^ N).natDegree = P.natDegree + N := by
  classical
  let := Fintype.ofFinite ι
  let N := (Finset.univ.sup fun i => (h i + z).natDegree) + 1
  refine ⟨N, fun i => ?_⟩
  have hN : (h i + z).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (h i + z).natDegree)
      (Finset.mem_univ i))
  have hmon : (P * X ^ N).Monic := hP.mul (monic_X_pow N)
  have hdeg : (P * X ^ N).natDegree = P.natDegree + N := by
    rw [natDegree_mul hP.ne_zero (monic_X_pow N).ne_zero, natDegree_X_pow]
  have hlt : (h i + z).degree < (P * X ^ N).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (lt_of_lt_of_le hN (Nat.le_add_left N P.natDegree))
  exact ⟨hmon.add_of_right hlt, (natDegree_add_eq_right_of_degree_lt hlt).trans hdeg⟩

/-- Both the residue and the common high-degree shift cancel in numerator differences. -/
theorem affine_residue_repair_sub (a b z P : F[X]) (N : ℕ) :
    (a + z + P * X ^ N) - (b + z + P * X ^ N) = a - b := by
  simp only [add_sub_add_right_eq_sub]

/-- Adding a modulus multiple preserves good-residue coprimality. -/
theorem isCoprime_affine_residue_repair {P h z : F[X]} (hP : Irreducible P)
    (hgood : ¬P ∣ h + z) (N : ℕ) : IsCoprime (h + z + P * X ^ N) P :=
  ((hP.isCoprime_or_dvd (h + z)).resolve_right hgood).symm.add_mul_left_left _

/-- The difference of repaired numerators retains a simple pole at the modulus. -/
theorem affine_residue_repair_derivative_ne_zero [PerfectField F]
    {P a b : F[X]} (hP : Irreducible P) (hdiff : ¬P ∣ a - b) (z : F[X]) (N : ℕ) :
    derivative ((a + z + P * X ^ N) - (b + z + P * X ^ N)) * P -
      ((a + z + P * X ^ N) - (b + z + P * X ^ N)) * derivative P ≠ 0 := by
  rw [affine_residue_repair_sub]
  have h1 : ¬P ∣ (1 : F[X]) := fun h => hP.not_isUnit (isUnit_of_dvd_one h)
  simpa only [one_mul] using
    (simple_pole_derivative_ne_zero (V := (1 : F[X])) hP hdiff h1)

/-- Consequently, the derivative numerators for two repaired affine forms are distinct. -/
theorem affine_residue_repair_derivative_ne [PerfectField F]
    {P a b : F[X]} (hP : Irreducible P) (hdiff : ¬P ∣ a - b) (z : F[X]) (N : ℕ) :
    derivative (a + z + P * X ^ N) * P - (a + z + P * X ^ N) * derivative P ≠
      derivative (b + z + P * X ^ N) * P - (b + z + P * X ^ N) * derivative P := by
  intro he
  apply affine_residue_repair_derivative_ne_zero hP hdiff z N
  rw [derivative_sub]
  calc
    _ = (derivative (a + z + P * X ^ N) * P - (a + z + P * X ^ N) * derivative P) -
        (derivative (b + z + P * X ^ N) * P - (b + z + P * X ^ N) * derivative P) := by
      ring
    _ = 0 := sub_eq_zero.mpr he

/-- Subtracting the common quotient shift permutes every sufficiently high monic stratum. -/
noncomputable def monicDegreeSubXPowEquiv (N d : ℕ) (hNd : N < d) :
    {f : F[X] // f.Monic ∧ f.natDegree = d} ≃
      {f : F[X] // f.Monic ∧ f.natDegree = d} :=
  Submission.ChowlaAndTwinPrimeOverFqT.monicDegreeTranslateEquiv d (-X ^ N)
    (by simpa only [degree_neg, degree_X_pow, Nat.cast_lt] using hNd)

/-- Evaluation formula for the equivalence `monicDegreeSubXPowEquiv`. -/
@[simp]
theorem monicDegreeSubXPowEquiv_apply (N d : ℕ) (hNd : N < d)
    (f : {f : F[X] // f.Monic ∧ f.natDegree = d}) :
    (monicDegreeSubXPowEquiv N d hNd f : F[X]) = f.val - X ^ N := by
  rfl

/-- The compensating variable translation preserves monicity and degree. -/
theorem monic_natDegree_sub_X_pow {f : F[X]} (hf : f.Monic) {d N : ℕ}
    (hdeg : f.natDegree = d) (hNd : N < d) :
    (f - X ^ N).Monic ∧ (f - X ^ N).natDegree = d :=
  (monicDegreeSubXPowEquiv N d hNd ⟨f, hf, hdeg⟩).prop

/-- The repaired numerator and translated quotient represent the same polynomial. -/
theorem affine_residue_repair_identity (h z P f : F[X]) (N : ℕ) :
    h + z + P * f = (h + z + P * X ^ N) + P * (f - X ^ N) := by
  ring

end ChowlaAndTwinPrimeOverFqT
