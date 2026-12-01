module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfZDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfTauDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaKernelDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfKernelDifferential
open UpperHalfPlane Complex
open TernaryThetaRectangularDiscriminant TernaryThetaSelectedDilation TernaryThetaCoordinates
open TernaryThetaHalfZRegularity TernaryThetaHalfSummandDifferential
open TernaryThetaHalfTauDifferential TernaryThetaKernelDifferential
open TernaryThetaSummandDifferential (weightLap)

lemma summable_summand (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) :
    Summable (fun w => summand odd M R r w z.re z.im τ.re τ.im) := by
  cases odd
  · simp only [summand,Bool.false_eq_true,↓reduceIte,
      TernaryThetaSummandDifferential.kernel_eq_scalarTerm,physicalPoint,scalarTerm_dilate]
    have h := (TernaryThetaRectangularEvenKernel.summable M R r (halfSource z) τ).mul_left (Real.sqrt τ.im : ℂ)
    simpa only [TernaryThetaRectangularEvenKernel.term,TernaryThetaSchwartz.gaussian_apply] using h
  · simp only [summand,↓reduceIte,TernaryThetaOddSummandDifferential.kernel_eq_test,
      physicalPoint,test_dilate]
    have h := (TernaryThetaRectangularVectorKernel.summable M R r (halfSource z) τ).mul_left ((τ.im^(3/2:ℝ) : ℝ) : ℂ)
    simpa only [TernaryThetaRectangularVectorKernel.term] using h

lemma normalized_eq_summand_tsum (odd : Bool) (M R : ℕ) (r : Residues M R) (z τ : ℍ) :
    normalized odd M R r z τ = ∑' w, summand odd M R r w z.re z.im τ.re τ.im := by
  have hz : logPoint (z.re,Real.log z.im) = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · exact Real.exp_log z.im_pos
  have h := normalized_eq_tsum odd M R r τ (z.re,Real.log z.im)
  simpa only [hz,logTerm_eq_summand odd M R r τ _ z.re z.im z.im_pos] using h

/-- Genuine source-target differential identity for every half-source rectangular component,
in the original source variable, with the essential odd shift two. -/
lemma intertwining (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (z τ : ℍ) :
    CompactQuotientGreen.Delta (fun p => normalized odd M R r p τ) z =
      4*weightedDelta (weight odd) (fun t => normalized odd M R r z t) τ -
        shift odd*normalized odd M R r z τ := by
  rw [TernaryThetaHalfZDifferential.Delta_eq_tsum]
  simp_rw [TernaryThetaHalfSummandDifferential.intertwining odd M R r _ z.re z.im τ.re τ.im z.im_pos τ.im_pos]
  rw [((summable_weight odd M R r z τ).mul_left 4).tsum_sub
    ((summable_summand odd M R r z τ).mul_left (shift odd)),tsum_mul_left,tsum_mul_left,
    ←normalized_eq_summand_tsum,←weightLap_eq_tsum]
  rw [weightedDelta_eq (weight odd) _
    (normalizedJet odd (PlaneJetSeries.sumJet (TernaryThetaRectangularTauJets.jet odd M R r (halfSource z))))
    (fun t => (normalizedJet_eq_normalized odd M R r z t).symm)]

end DirichletWeylBound.TernaryThetaHalfKernelDifferential
