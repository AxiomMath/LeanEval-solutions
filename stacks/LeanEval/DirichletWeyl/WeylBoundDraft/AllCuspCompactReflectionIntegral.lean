module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactFrequencyReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactColumnIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspStrictPositiveData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactReflectionIntegral
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspColumnFunctionalEquation
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integral_reflect (j : SingularCusp χ) (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    AllCuspColumnCompactIntegral.value χ j (CompactFrequencyReflection.reflect a) z=
      ∫t : ℝ,a.val t*AllCuspNormalizedContinuation.column χ j z (point (-t)) := by
  rw [←integral_neg_eq_self (fun t : ℝ=>a.val t*AllCuspNormalizedContinuation.column χ j z (point (-t)))]
  simp only [AllCuspColumnCompactIntegral.value,CompactFrequencyReflection.reflect,neg_neg]
  rfl

lemma integrable_negative (hχ : χ^2≠1) (j : SingularCusp χ)
    (a : CompactSmoothL2Tests.space) (z : UpperHalfPlane) :
    Integrable (fun t : ℝ=>a.val t*AllCuspNormalizedContinuation.column χ j z (point (-t))) := by
  have h := (AllCuspCompactColumnIntegral.integrable_original χ hχ j
    (CompactFrequencyReflection.reflect a) z).comp_neg
  simpa only [CompactFrequencyReflection.reflect,neg_neg] using h

/-- Exact reflected compact-column integrals equal the literal scattered positive integrals. -/
lemma sum_scattered (hχ : χ^2≠1) (g : SingularCusp χ→StrictPositiveSmoothL2.space) (z : UpperHalfPlane) :
    (∑ j : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ j
      (CompactFrequencyReflection.reflect (g j).val) z)=
      ∑ i : SingularCusp χ,(2*Real.pi:ℂ)⁻¹*AllCuspColumnCompactIntegral.value χ i
        (AllCuspStrictPositiveData.scattered χ g i).val z := by
  rw [←Finset.mul_sum,←Finset.mul_sum]
  congr 1
  simp only [integral_reflect]
  rw [←integral_finsetSum _ (fun j _=>integrable_negative χ hχ j (g j).val z)]
  rw [AllCuspStrictPositiveData.integral_column_combination]
  rw [integral_finsetSum _ (fun i _=>AllCuspCompactColumnIntegral.integrable_original χ hχ i
    (AllCuspStrictPositiveData.scattered χ g i).val z)]
  rfl

end DirichletWeylBound.AllCuspCompactReflectionIntegral
