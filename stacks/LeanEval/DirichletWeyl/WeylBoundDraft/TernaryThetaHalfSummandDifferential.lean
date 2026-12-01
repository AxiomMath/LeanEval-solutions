module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfZRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfComponentIntegrability
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaOddSummandDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfSummandDifferential
open UpperHalfPlane Complex TernaryThetaCoordinates
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorKernel
open TernaryThetaPartialDerivatives TernaryThetaSelectedDilation TernaryThetaHalfZRegularity
open TernaryThetaSummandDifferential (weightLap)
open scoped ContDiff

/-- One genuine normalized summand at the exact physical point, in original source coordinates. -/
def summand (odd : Bool) (M R : ℕ) (r : Residues M R) (w : Fin 3 → ℤ)
    (x y u v : ℝ) : ℂ :=
  if odd then TernaryThetaOddSummandDifferential.kernel (2*Real.pi) x y u v (physicalPoint M R r w)
  else TernaryThetaSummandDifferential.kernel (2*Real.pi) x y u v (physicalPoint M R r w)

def weight (odd : Bool) : ℝ := if odd then -1/2 else 1/2
def shift (odd : Bool) : ℂ := if odd then 2 else 0

def normalized (odd : Bool) (M R : ℕ) (r : Residues M R) (z τ : ℍ) : ℂ :=
  if odd then TernaryThetaHalfComponentIntegrability.oddKernel M R r z τ
  else TernaryThetaHalfComponentIntegrability.evenKernel M R r z τ

lemma intertwining (odd : Bool) (M R : ℕ) (r : Residues M R) (w : Fin 3 → ℤ)
    (x y u v : ℝ) (hy : 0 < y) (hv : 0 < v) :
    weightLap 0 (fun x y => summand odd M R r w x y u v) x y =
      4*weightLap (weight odd) (fun u v => summand odd M R r w x y u v) u v -
        shift odd*summand odd M R r w x y u v := by
  cases odd
  · simpa only [summand,weight,shift,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero] using
      TernaryThetaSummandDifferential.intertwining (2*Real.pi) x y u v (physicalPoint M R r w) hy hv
  · exact TernaryThetaOddSummandDifferential.intertwining (2*Real.pi) x y u v (physicalPoint M R r w) hy hv

lemma logTerm_eq_summand (odd : Bool) (M R : ℕ) (r : Residues M R) (τ : ℍ)
    (w : Fin 3 → ℤ) (x y : ℝ) (hy : 0 < y) :
    logTerm odd M R r τ w (x,Real.log y) = summand odd M R r w x y τ.re τ.im := by
  cases odd
  · have h := TernaryThetaSummandDifferential.kernel_eq_scalarTerm
      (logPoint (x,Real.log y)) τ (physicalPoint M R r w)
    simpa only [logTerm,summand,Bool.false_eq_true,↓reduceIte,logPoint_re,logPoint_im,Real.exp_log hy] using h.symm
  · have h := TernaryThetaOddSummandDifferential.kernel_eq_test
      (logPoint (x,Real.log y)) τ (physicalPoint M R r w)
    rw [TernaryThetaOddSchwartz.test_apply] at h
    simpa only [logTerm,summand,↓reduceIte,logPoint_re,logPoint_im,Real.exp_log hy,
      TernaryThetaNegativeJets.logNegative] using h.symm

lemma normalized_eq_tsum (odd : Bool) (M R : ℕ) (r : Residues M R) (τ : ℍ) (p : ℝ × ℝ) :
    normalized odd M R r (logPoint p) τ = ∑' w, logTerm odd M R r τ w p := by
  cases odd
  · simp only [normalized,logTerm,Bool.false_eq_true,↓reduceIte,
      TernaryThetaHalfComponentIntegrability.evenKernel,TernaryThetaRectangularEvenKernel.normalized,
      TernaryThetaRectangularEvenKernel.raw,TernaryThetaRectangularEvenKernel.term,
      TernaryThetaSchwartz.gaussian_apply,physicalPoint,scalarTerm_dilate,tsum_mul_left]
  · simp only [normalized,logTerm,↓reduceIte,
      TernaryThetaHalfComponentIntegrability.oddKernel,TernaryThetaRectangularVectorKernel.normalized,
      TernaryThetaRectangularVectorKernel.raw,TernaryThetaRectangularVectorKernel.term,
      TernaryThetaOddSchwartz.test_apply,TernaryThetaNegativeJets.logNegative,physicalPoint,
      negative_dilate,scalarTerm_dilate,tsum_mul_left]

lemma contDiff_normalized (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (τ : ℍ) :
    ContDiff ℝ ∞ (fun p => normalized odd M R r (logPoint p) τ) := by
  simp_rw [normalized_eq_tsum]
  exact CompactSmoothSeries.contDiff_tsum (logTerm_smooth odd M R r τ) (logTerm_bounds odd M R r τ)

end DirichletWeylBound.TernaryThetaHalfSummandDifferential
