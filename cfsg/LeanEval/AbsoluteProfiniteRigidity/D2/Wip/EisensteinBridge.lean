module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Eisenstein
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.FiniteGeneration
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

namespace Submission

open Polynomial QuadraticAlgebra
open scoped IntermediateField

abbrev EisensteinFrac := FractionRing EisensteinInt

def eisensteinTheta : EisensteinInt := ⟨0, 1⟩
def sqrtNegThree : EisensteinInt := ⟨-1, 2⟩

lemma sqrtNegThree_eq_two_theta_sub_one :
    sqrtNegThree = 2 * eisensteinTheta - 1 := by
  rfl

lemma eisenstein_decompose (z : EisensteinInt) :
    z = (z.re : EisensteinInt) + (z.im : EisensteinInt) * eisensteinTheta := by
  apply QuadraticAlgebra.ext <;> simp [eisensteinTheta]

noncomputable def sqrtNegThreeFrac : EisensteinFrac :=
  algebraMap EisensteinInt EisensteinFrac sqrtNegThree

lemma sqrtNegThree_sq : sqrtNegThree ^ 2 = (-3 : EisensteinInt) := by
  rfl

lemma sqrtNegThreeFrac_sq : sqrtNegThreeFrac ^ 2 = (-3 : EisensteinFrac) := by
  rw [sqrtNegThreeFrac, ← map_pow, sqrtNegThree_sq, map_neg, map_ofNat]

private lemma thetaFrac_mem_adjoin :
    algebraMap EisensteinInt EisensteinFrac eisensteinTheta ∈
      ℚ⟮sqrtNegThreeFrac⟯ := by
  have hsqrt : sqrtNegThreeFrac ∈ ℚ⟮sqrtNegThreeFrac⟯ :=
    IntermediateField.mem_adjoin_simple_self ℚ sqrtNegThreeFrac
  have heq : algebraMap EisensteinInt EisensteinFrac eisensteinTheta =
      (sqrtNegThreeFrac + 1) / 2 := by
    rw [sqrtNegThreeFrac, sqrtNegThree_eq_two_theta_sub_one, map_sub, map_mul,
      map_ofNat, map_one]
    field_simp
    ring
  rw [heq]
  exact (ℚ⟮sqrtNegThreeFrac⟯).div_mem
    ((ℚ⟮sqrtNegThreeFrac⟯).add_mem hsqrt (ℚ⟮sqrtNegThreeFrac⟯).one_mem)
    ((ℚ⟮sqrtNegThreeFrac⟯).natCast_mem 2)

lemma adjoin_sqrtNegThreeFrac_eq_top : ℚ⟮sqrtNegThreeFrac⟯ = ⊤ := by
  let S : IntermediateField ℚ EisensteinFrac := ℚ⟮sqrtNegThreeFrac⟯
  have hrange : Set.range (algebraMap EisensteinInt EisensteinFrac) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    change algebraMap EisensteinInt EisensteinFrac z ∈ S
    rw [eisenstein_decompose z, map_add, map_mul]
    simpa only [map_intCast] using S.add_mem (S.intCast_mem z.re)
      (S.mul_mem (S.intCast_mem z.im) thetaFrac_mem_adjoin)
  apply top_unique
  intro x _
  have hle : Subfield.closure (Set.range (algebraMap EisensteinInt EisensteinFrac)) ≤
      S.toSubfield := Subfield.closure_le.mpr hrange
  apply hle
  rw [IsFractionRing.closure_range_algebraMap EisensteinInt EisensteinFrac]
  trivial

noncomputable def negThreePolynomial : ℚ[X] := X ^ 2 + C 3

noncomputable instance eisensteinFracIsSplittingField :
    Polynomial.IsSplittingField ℚ EisensteinFrac negThreePolynomial := by
  apply isSplittingField_iff_intermediateField.mpr
  have hroot : Polynomial.eval sqrtNegThreeFrac
      (negThreePolynomial.map (algebraMap ℚ EisensteinFrac)) = 0 := by
    simp [negThreePolynomial, sqrtNegThreeFrac_sq]
  have hsplits :
      (negThreePolynomial.map (algebraMap ℚ EisensteinFrac)).Splits :=
    Polynomial.Splits.of_natDegree_eq_two (by simp [negThreePolynomial]) hroot
  refine ⟨hsplits, ?_⟩
  have hrootmem : sqrtNegThreeFrac ∈ negThreePolynomial.rootSet EisensteinFrac := by
    rw [Polynomial.mem_rootSet]
    refine ⟨?_, ?_⟩
    · intro hzero
      have hcoeff := congrArg (fun p : ℚ[X] => p.coeff 0) hzero
      norm_num [negThreePolynomial] at hcoeff
    simpa [Polynomial.aeval_def] using hroot
  apply top_unique
  rw [← adjoin_sqrtNegThreeFrac_eq_top]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  simp only [Set.mem_singleton_iff] at hx
  subst x
  exact IntermediateField.subset_adjoin ℚ (negThreePolynomial.rootSet EisensteinFrac) hrootmem

noncomputable instance eisensteinIntegralClosure :
    IsIntegralClosure EisensteinInt ℤ EisensteinFrac :=
  IsIntegralClosure.of_isIntegrallyClosed EisensteinInt ℤ EisensteinFrac

noncomputable def eisensteinFracEquivSplittingField :
    EisensteinFrac ≃ₐ[ℚ]
      (X ^ 2 + C ((3 : ℕ) : ℚ)).SplittingField := by
  change EisensteinFrac ≃ₐ[ℚ] negThreePolynomial.SplittingField
  exact Polynomial.IsSplittingField.algEquiv EisensteinFrac negThreePolynomial

noncomputable def ringOfIntegersThreeEquivEisenstein :
    AbsoluteProfiniteRigidity.RingOfIntegers 3 ≃+* EisensteinInt :=
  (NumberField.RingOfIntegers.mapRingEquiv
      eisensteinFracEquivSplittingField.toRingEquiv.symm).trans
    (NumberField.RingOfIntegers.equiv EisensteinInt)

noncomputable instance ringOfIntegersThreeEuclideanDomain :
    EuclideanDomain (AbsoluteProfiniteRigidity.RingOfIntegers 3) :=
  RingEquiv.euclideanDomain ringOfIntegersThreeEquivEisenstein

theorem bianchiGroup_fg :
    Group.FG (AbsoluteProfiniteRigidity.BianchiGroup 3) := by
  let _ : NumberField
      ((X ^ 2 + C ((3 : ℕ) : ℚ)).SplittingField) :=
    NumberField.of_module_finite ℚ _
  exact fg_psl2_of_euclidean

end Submission
