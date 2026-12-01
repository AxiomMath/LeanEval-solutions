module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeOverlap
public import LeanEval.Chowla.ChowlaDraft.SimplePoleDerivative

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Prime residue splitting separates derivatives of distinct rational shifts. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical ChowlaAndTwinPrimeOverFqT
variable {F : Type*} [Field F]

/-- A common residue shift cancels in the difference of the two rational functions. -/
theorem derivativeCrossNumerator_prime_residue (ai Mi aj Mj P z : F[X]) :
    derivativeCrossNumerator (ai+z*Mi) (Mi*P) (aj+z*Mj) (Mj*P) =
      P^2 * (derivative (ai*Mj-aj*Mi)*(Mi*Mj*P) -
        (ai*Mj-aj*Mi)*derivative (Mi*Mj*P)) := by
  simp only [derivativeCrossNumerator, rationalDerivNumerator, derivative_add,
    derivative_sub, derivative_mul]
  ring

/-- An avoiding prime gives a simple pole, hence distinct derivatives in every residue class. -/
theorem derivativeCrossNumerator_prime_residue_ne_zero [PerfectField F]
    {P ai Mi aj Mj : F[X]} (hP : Irreducible P)
    (hM : ¬P∣Mi*Mj) (ha : ¬P∣ai*Mj-aj*Mi) (z : F[X]) :
    derivativeCrossNumerator (ai+z*Mi) (Mi*P) (aj+z*Mj) (Mj*P) ≠ 0 := by
  rw [derivativeCrossNumerator_prime_residue]
  exact mul_ne_zero (pow_ne_zero 2 hP.ne_zero)
    (simple_pole_derivative_ne_zero hP ha hM)

/-- Good prime residues preserve coprimality after the common monic repair. -/
theorem isCoprime_prime_residue_repair {a M P z : F[X]} (hP : Irreducible P)
    (hcop : IsCoprime M a) (hgood : ¬P∣a+z*M) (e : ℕ) :
    IsCoprime (M*P) (a+(z+P*X^e)*M) := by
  apply (hcop.add_mul_right_right (z+P*X^e)).mul_left
  have h := ((hP.isCoprime_or_dvd (a+z*M)).resolve_right hgood).add_mul_right_right (X^e*M)
  convert h using 1
  ring

variable {ι : Type*} [Fintype ι]

/-- One of `card ι+1` consecutive degrees avoids all affine degree coincidences. -/
theorem exists_small_affine_degree_shift (a M : ι → F[X]) (t : ℕ) :
    ∃ e : ℕ, e≤ Fintype.card ι ∧ ∀ i, (a i).natDegree≠t+e+(M i).natDegree := by
  let bad := Finset.univ.image (fun i : ι => (a i).natDegree-t-(M i).natDegree)
  have hbad : bad.card≤ Fintype.card ι :=
    (Finset.card_image_le).trans_eq Finset.card_univ
  have hnot : ¬Finset.range (Fintype.card ι+1)⊆bad := by
    intro h
    have hcard := Finset.card_le_card h
    rw [Finset.card_range] at hcard
    omega
  obtain ⟨e,he,hebad⟩ := Finset.not_subset.mp hnot
  refine ⟨e, by have := Finset.mem_range.mp he; omega, ?_⟩
  intro i hi
  apply hebad
  apply Finset.mem_image.mpr
  refine ⟨i,Finset.mem_univ _,?_⟩
  omega

/-- Repair all numerators by one short monic common shift. The shift degree is
at most the prime degree plus the number of forms. -/
theorem exists_monic_prime_residue_repair (a M : ι → F[X])
    (ha : ∀ i, (a i).Monic) (hM : ∀ i, (M i).Monic)
    {P z : F[X]} (hP : P.Monic) (hz : z.degree< P.natDegree) :
    ∃ e : ℕ, e≤ Fintype.card ι ∧
      (z+P*X^e).Monic ∧ (z+P*X^e).natDegree=P.natDegree+e ∧
      ∀ i, (a i+(z+P*X^e)*M i).Monic ∧
        (a i+(z+P*X^e)*M i).natDegree=
          max (a i).natDegree (P.natDegree+e+(M i).natDegree) := by
  obtain ⟨e,he,havoid⟩ := exists_small_affine_degree_shift a M P.natDegree
  have hPX : (P*X^e).Monic := hP.mul (monic_X_pow e)
  have hPXdeg : (P*X^e).natDegree=P.natDegree+e := by
    rw [natDegree_mul hP.ne_zero (monic_X_pow e).ne_zero,natDegree_X_pow]
  have hlt : z.degree<(P*X^e).degree := by
    rw [degree_eq_natDegree hPX.ne_zero,hPXdeg]
    exact hz.trans_le (by exact_mod_cast Nat.le_add_right P.natDegree e)
  have hL : (z+P*X^e).Monic := hPX.add_of_right hlt
  have hLdeg : (z+P*X^e).natDegree=P.natDegree+e :=
    (natDegree_add_eq_right_of_degree_lt hlt).trans hPXdeg
  refine ⟨e,he,hL,hLdeg,?_⟩
  intro i
  have hm : ((z+P*X^e)*M i).Monic := hL.mul (hM i)
  have hmd : ((z+P*X^e)*M i).natDegree=P.natDegree+e+(M i).natDegree := by
    rw [natDegree_mul hL.ne_zero (hM i).ne_zero,hLdeg]
  have hne : (a i).natDegree≠((z+P*X^e)*M i).natDegree := by
    simpa only [hmd] using havoid i
  refine ⟨?_,?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · apply hm.add_of_right
      rw [degree_eq_natDegree (ha i).ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast h
    · apply (ha i).add_of_left
      rw [degree_eq_natDegree (ha i).ne_zero, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast h
  · rcases lt_or_gt_of_ne hne with h | h
    · rw [natDegree_add_eq_right_of_natDegree_lt h,hmd,max_eq_right]
      exact (hmd ▸ h).le
    · rw [natDegree_add_eq_left_of_natDegree_lt h,max_eq_left]
      exact (hmd ▸ h).le

/-- The compensating quotient translation leaves the original affine polynomial unchanged. -/
theorem prime_residue_repair_identity (a M P z f : F[X]) (e : ℕ) :
    a+(z+P*f)*M = (a+(z+P*X^e)*M)+(f-X^e)*(M*P) := by ring

end ChowlaAndTwinPrimeOverFqT
