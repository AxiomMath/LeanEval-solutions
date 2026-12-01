module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationJetProjection
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedOddTauDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedRegularity
open UpperHalfPlane Complex MeasureTheory EisensteinSpatialKernel
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaAffineSourceSpace TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open TernaryThetaSelectedDilation TernaryThetaRectangularTauJets

/-- Actual projected mixed raw kernel jets; the projection is the genuine finite source image. -/
def kernelJet (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z : ℍ) (j k : ℕ) (p : Plane) : ℂ :=
  project N (fun s => PlaneJetSeries.sumJet (jet odd (width N) (period N) s (halfSource z)) j k p) r

lemma kernelJet_derivatives (odd : Bool) (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z : ℍ) :
    ∀ j k p, 0 < p.2 → HasFDerivAt (kernelJet odd N r z j k)
      (gradient (kernelJet odd N r z (j+1) k p) (kernelJet odd N r z j (k+1) p)) p :=
  FinitePermutationJetProjection.derivatives (image N) _
    (fun s => sumJet_derivatives odd (width N) (period N) s (halfSource z)) r

lemma even_kernel_eq (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.even N r z τ =
      TernaryThetaCosetTauDifferential.normalizedJet (kernelJet false N r z) τ.re τ.im := by
  unfold TernaryThetaAffineProjectedKernels.even TernaryThetaRectangularEvenKernel.normalized
  simp_rw [even_raw_eq]
  change project N ((Real.sqrt τ.im : ℂ) • _) r =
    ((Real.sqrt τ.im : ℂ) • project N _) r
  rw [map_smul]

lemma odd_kernel_eq (N : ℕ) [NeZero N]
    (r : Residues (width N) (period N)) (z τ : ℍ) :
    TernaryThetaAffineProjectedKernels.odd N r z τ =
      TernaryThetaRamifiedOddTauDifferential.normalizedJet (kernelJet true N r z) τ.re τ.im := by
  unfold TernaryThetaAffineProjectedKernels.odd TernaryThetaRectangularVectorKernel.normalized
  simp_rw [odd_raw_eq]
  rw [TernaryThetaRamifiedOddTauDifferential.normalizedJet,
    OddSqrtProductDifferential.value_eq_rpow τ.im_pos]
  change project N (((τ.im^(3/2:ℝ) : ℝ) : ℂ) • _) r =
    (((τ.im^(3/2:ℝ) : ℝ) : ℂ) • project N _) r
  rw [map_smul]

/-- Genuine projected original-domain mixed integral jets with unchanged covering degree. -/
def liftJet (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (r : Residues (width N) (period N)) (j k : ℕ) (p : Plane) : ℂ :=
  (coveringDegree N : ℂ)⁻¹ * project N
    (fun s => TernaryThetaHalfIntegralJets.integralJet odd N (width N) (period N) s F j k p) r

lemma liftJet_derivatives (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues (width N) (period N)) :
    ∀ j k p, 0 < p.2 → HasFDerivAt (liftJet odd N F r j k)
      (gradient (liftJet odd N F r (j+1) k p) (liftJet odd N F r j (k+1) p)) p := by
  intro j k p hp
  have h := (FinitePermutationJetProjection.derivatives (image N) _
    (fun s j k p hp => TernaryThetaHalfIntegralJets.hasFDerivAt_integralJet
      odd N (width N) (period N) s F hF hd j k hp) r j k p hp).const_mul
        (coveringDegree N : ℂ)⁻¹
  refine h.congr_fderiv ?_
  · apply ContinuousLinearMap.ext
    intro v
    simp only [gradient_apply, liftJet, smul_apply, smul_eq_mul]
    dsimp only [TernaryThetaAffineSourceSpace.project, FinitePermutationProjector.linear, LinearMap.coe_mk, AddHom.coe_mk]
    ring

lemma integral_kernelJet (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues (width N) (period N))
    (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    (∫ z in domain N, star (F z)*kernelJet odd N r z j k p) =
      project N (fun s => TernaryThetaHalfIntegralJets.integralJet
        odd N (width N) (period N) s F j k p) r := by
  have he (z : ℍ) : star (F z)*kernelJet odd N r z j k p =
      project N (fun s => TernaryThetaHalfIntegralJets.integrand
        odd (width N) (period N) s F j k p z) r := by
    change (star (F z) • project N _) r = project N (star (F z) • _) r
    rw [map_smul]
  simp_rw [he]
  exact TernaryThetaAffineProjectedLifts.integral_project N _ _
    (fun s => TernaryThetaHalfIntegralJets.integrable_integrand
      odd N (width N) (period N) s F hF hd j k hp) r

lemma integrable_kernelJet (odd : Bool) (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : Continuous F) (hd : AllCuspDecay F) (r : Residues (width N) (period N))
    (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    Integrable (fun z => star (F z)*kernelJet odd N r z j k p) (volume.restrict (domain N)) := by
  have he (z : ℍ) : star (F z)*kernelJet odd N r z j k p =
      project N (fun s => TernaryThetaHalfIntegralJets.integrand
        odd (width N) (period N) s F j k p z) r := by
    change (star (F z) • project N _) r = project N (star (F z) • _) r
    rw [map_smul]
  simp_rw [he]
  exact TernaryThetaAffineProjectedLifts.integrable_project N _ _
    (fun s => TernaryThetaHalfIntegralJets.integrable_integrand
      odd N (width N) (period N) s F hF hd j k hp) r

lemma even_lift_eq (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (r : Residues (width N) (period N)) (τ : ℍ) :
    TernaryThetaAffineProjectedLifts.even N F r τ =
      TernaryThetaCosetTauDifferential.normalizedJet (liftJet false N F r) τ.re τ.im := by
  unfold TernaryThetaAffineProjectedLifts.even
  simp_rw [even_kernel_eq, TernaryThetaCosetTauDifferential.normalizedJet,
    mul_left_comm (star (F _))]
  rw [integral_const_mul, integral_kernelJet false N F hF hd r 0 0 τ.im_pos]
  unfold liftJet
  ring

lemma odd_lift_eq (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) (r : Residues (width N) (period N)) (τ : ℍ) :
    TernaryThetaAffineProjectedLifts.odd N F r τ =
      TernaryThetaRamifiedOddTauDifferential.normalizedJet (liftJet true N F r) τ.re τ.im := by
  unfold TernaryThetaAffineProjectedLifts.odd
  simp_rw [odd_kernel_eq, TernaryThetaRamifiedOddTauDifferential.normalizedJet,
    mul_left_comm (star (F _))]
  rw [integral_const_mul, integral_kernelJet true N F hF hd r 0 0 τ.im_pos]
  unfold liftJet
  ring

end DirichletWeylBound.TernaryThetaAffineProjectedRegularity
