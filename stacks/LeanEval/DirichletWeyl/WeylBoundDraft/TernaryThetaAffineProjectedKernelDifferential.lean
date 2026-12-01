module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedRegularity
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationSourceDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationWeightedJetProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedKernelDifferential
open UpperHalfPlane Complex CompactQuotientGreen
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaAffineSourceSpace TernaryThetaSelectedDilation
open TernaryThetaHalfSummandDifferential TernaryThetaHalfTauDifferential
open TernaryThetaAffineProjectedRegularity TernaryThetaKernelDifferential
open scoped ContDiff

/-- Parity notation for the two frozen genuine projected kernels. -/
def kernel (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) : ℂ :=
  if odd then TernaryThetaAffineProjectedKernels.odd N r z τ
  else TernaryThetaAffineProjectedKernels.even N r z τ

lemma kernel_project (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    kernel odd N r z τ = FinitePermutationProjector.project (image N)
      (fun s => normalized odd (width N) (period N) s z τ) r := by
  cases odd <;> rfl

lemma half_smooth (odd : Bool) (M R : ℕ) [NeZero M] [NeZero R]
    (r : Residues M R) (τ : ℍ) :
    ContDiffOn ℝ ∞ (coord (fun z => normalized odd M R r z τ)) CompactPoincareSeries.upper := by
  rw [←TernaryThetaHalfZDifferential.ordinary_onH odd M R r τ]
  have h : ContDiffOn ℝ ∞ (ComplexPlaneLaplacian.planeCoord
      (TernaryThetaHalfZDifferential.ordinary odd M R r τ)) CompactPoincareSeries.upper :=
    (TernaryThetaHalfZDifferential.contDiffOn_ordinary odd M R r τ).comp
      Complex.equivRealProdCLM.contDiff.contDiffOn (fun _ hz => hz)
  exact h.congr (fun _ hz => ComplexPlaneLaplacian.coord_onH_eq hz)

lemma smooth (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (τ : ℍ) :
    ContDiffOn ℝ ∞ (coord (fun z => kernel odd N r z τ)) CompactPoincareSeries.upper := by
  simp_rw [kernel_project]
  exact FinitePermutationSourceDifferential.smooth (image N) _
    (fun s => half_smooth odd (width N) (period N) s τ) r

lemma kernel_eq_normalizedJet (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    kernel odd N r z τ = normalizedJet odd (kernelJet odd N r z) τ.re τ.im := by
  cases odd
  · exact even_kernel_eq N r z τ
  · exact odd_kernel_eq N r z τ

lemma target_project (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    weightedDelta (weight odd) (fun t => kernel odd N r z t) τ =
      FinitePermutationProjector.project (image N)
        (fun s => weightedDelta (weight odd) (fun t => normalized odd (width N) (period N) s z t) τ) r := by
  rw [weightedDelta_eq (weight odd) _ (normalizedJet odd (kernelJet odd N r z))
    (kernel_eq_normalizedJet odd N r z)]
  have h (s : Residues (width N) (period N)) :
      weightedDelta (weight odd) (fun t => normalized odd (width N) (period N) s z t) τ =
        TernaryThetaSummandDifferential.weightLap (weight odd) (normalizedJet odd
          (PlaneJetSeries.sumJet (TernaryThetaRectangularTauJets.jet odd (width N) (period N) s (halfSource z)))) τ.re τ.im :=
    weightedDelta_eq (weight odd) _ _
      (fun t => (normalizedJet_eq_normalized odd (width N) (period N) s z t).symm) τ
  simp_rw [h]
  exact FinitePermutationWeightedJetProjection.weighted (image N) odd _
    (fun s => TernaryThetaRectangularTauJets.sumJet_derivatives odd (width N) (period N) s (halfSource z))
    r τ.re τ.im τ.im_pos

/-- Source-target differential identity for EVERY frozen source-invariant projected component. -/
lemma intertwining (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    Delta (fun p => kernel odd N r p τ) z =
      4*weightedDelta (weight odd) (fun t => kernel odd N r z t) τ - shift odd*kernel odd N r z τ := by
  rw [target_project]
  simp_rw [kernel_project]
  rw [FinitePermutationSourceDifferential.Delta_project (image N) _
    (fun s => (half_smooth odd (width N) (period N) s τ).of_le (by simp)) r z]
  simp_rw [TernaryThetaHalfKernelDifferential.intertwining]
  simp only [FinitePermutationProjector.project,Finset.sum_sub_distrib,←Finset.mul_sum]
  ring

lemma even_intertwining (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    Delta (fun p => TernaryThetaAffineProjectedKernels.even N r p τ) z =
      4*weightedDelta (1/2) (fun t => TernaryThetaAffineProjectedKernels.even N r z t) τ := by
  simpa only [kernel,weight,shift,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero] using
    intertwining false N r z τ

lemma odd_intertwining (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    Delta (fun p => TernaryThetaAffineProjectedKernels.odd N r p τ) z =
      4*weightedDelta (-1/2) (fun t => TernaryThetaAffineProjectedKernels.odd N r z t) τ -
        2*TernaryThetaAffineProjectedKernels.odd N r z τ :=
  intertwining true N r z τ

end DirichletWeylBound.TernaryThetaAffineProjectedKernelDifferential
