module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfCoordinateGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePermutationSourceGradient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLiftDifferential

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedCoordinateGradient
open UpperHalfPlane Complex Set Filter
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaAffineSourceSpace TernaryThetaAffineProjectedKernelDifferential
open TernaryThetaHalfSummandDifferential TernaryThetaHalfTauDifferential
open TernaryThetaAffineProjectedRegularity TernaryThetaKernelDifferential
open FiniteTileDecayPairing CompactEuclideanGreen CompactQuotientGreen HyperbolicProductBounds
open scoped ContDiff

variable (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))

def scaledGradient (τ : ℍ) (v : ℂ) (z : ℍ) : ℂ := scaledDerivative (fun w => kernel odd N r w τ) v z

lemma continuous_scaledGradient (τ : ℍ) (v : ℂ) : Continuous (scaledGradient odd N r τ v) := by
  have hd : Continuous (fun z : ℍ => D (coord (fun w => kernel odd N r w τ)) v z) :=
    (smoothOn_D (smooth odd N r τ) v).continuousOn.comp_continuous continuous_coe (fun z => z.im_pos)
  exact (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).mul hd

lemma scaledGradient_project (τ : ℍ) (v : ℂ) (z : ℍ) :
    scaledGradient odd N r τ v z = FinitePermutationProjector.project (image N)
      (fun s => TernaryThetaHalfCoordinateGradient.scaledGradient odd (width N) (period N) s τ v z) r := by
  unfold scaledGradient
  simp_rw [kernel_project]
  exact FinitePermutationSourceGradient.scaled_project (image N) _
    (fun s => (half_smooth odd (width N) (period N) s τ).of_le (by simp)) r v z

lemma gradient_growth (τ : ℍ) :
    PolynomialGrowth (scaledGradient odd N r τ 1) 6 ∧
      PolynomialGrowth (scaledGradient odd N r τ Complex.I) 6 := by
  constructor
  · change PolynomialGrowth (fun z => scaledGradient odd N r τ 1 z) 6
    simp_rw [scaledGradient_project]
    exact FinitePermutationSourceGradient.polynomial_project (image N) _ 6
      (fun s => (TernaryThetaHalfCoordinateGradient.gradient_growth odd (width N) (period N) s τ).1) r
  · change PolynomialGrowth (fun z => scaledGradient odd N r τ Complex.I z) 6
    simp_rw [scaledGradient_project]
    exact FinitePermutationSourceGradient.polynomial_project (image N) _ 6
      (fun s => (TernaryThetaHalfCoordinateGradient.gradient_growth odd (width N) (period N) s τ).2) r

lemma kernel_growth (τ : ℍ) : PolynomialGrowth (fun z => kernel odd N r z τ) 6 := by
  simp_rw [kernel_project]
  apply FinitePermutationSourceGradient.polynomial_project (image N) _ 6 _ r
  intro s σ
  cases odd
  · exact TernaryThetaHalfCuspBounds.even_normalized_bound (width N) (period N) s σ τ.im_pos τ.im
      |>.imp (fun _ h => ⟨h.1,fun z hx hy => h.2 z hx hy τ le_rfl le_rfl⟩)
  · exact TernaryThetaHalfCuspBounds.odd_normalized_bound (width N) (period N) s σ τ.im_pos τ.im
      |>.imp (fun _ h => ⟨h.1,fun z hx hy => h.2 z hx hy τ le_rfl le_rfl⟩)

lemma jet_growth (τ : ℍ) (j k : ℕ) :
    PolynomialGrowth (fun z => kernelJet odd N r z j k (τ.re,τ.im)) 6 := by
  change PolynomialGrowth (fun z => FinitePermutationProjector.project (image N)
    (fun s => PlaneJetSeries.sumJet (TernaryThetaRectangularTauJets.jet odd (width N) (period N) s
      (TernaryThetaSelectedDilation.halfSource z)) j k (τ.re,τ.im)) r) 6
  apply FinitePermutationSourceGradient.polynomial_project (image N) _ 6 _ r
  intro s σ
  obtain ⟨C,hC,t,h⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound odd (width N) (period N) s τ.im_pos j k
  obtain ⟨B,hB,hb⟩ := TernaryThetaHalfCuspBounds.even_normalized_bound (width N) (period N) s σ t.im_pos t.im
  refine ⟨C*B,mul_nonneg hC hB,fun z hx hy => ?_⟩
  exact (h (σ • z) (τ.re,τ.im) le_rfl).trans
    (by simpa only [TernaryThetaHalfComponentIntegrability.evenKernel, mul_assoc] using mul_le_mul_of_nonneg_left (hb z hx hy t le_rfl le_rfl) hC)

lemma target_laplacian_growth (τ : ℍ) :
    PolynomialGrowth (fun z => weightedDelta (weight odd) (fun t => kernel odd N r z t) τ) 6 := by
  have he (z : ℍ) : weightedDelta (weight odd) (fun t => kernel odd N r z t) τ =
      normalFactor odd τ.im * (-(τ.im:ℂ)^2*
        (kernelJet odd N r z 2 0 (τ.re,τ.im)+kernelJet odd N r z 0 2 (τ.re,τ.im)) +
        xFactor odd τ.im*kernelJet odd N r z 1 0 (τ.re,τ.im) -
        yFactor odd τ.im*kernelJet odd N r z 0 1 (τ.re,τ.im)) := by
    rw [weightedDelta_eq (weight odd) _ (normalizedJet odd (kernelJet odd N r z))
      (kernel_eq_normalizedJet odd N r z)]
    exact weight_formula odd _ (kernelJet_derivatives odd N r z) τ.re τ.im τ.im_pos
  simp_rw [he]
  exact (((((jet_growth odd N r τ 2 0).add (jet_growth odd N r τ 0 2)).const_mul _).add
    ((jet_growth odd N r τ 1 0).const_mul _)).sub ((jet_growth odd N r τ 0 1).const_mul _)).const_mul _

lemma laplacian_growth (τ : ℍ) : PolynomialGrowth (fun z => Delta (fun w => kernel odd N r w τ) z) 6 := by
  simp_rw [TernaryThetaAffineProjectedKernelDifferential.intertwining]
  exact ((target_laplacian_growth odd N r τ).const_mul 4).sub ((kernel_growth odd N r τ).const_mul (shift odd))

end DirichletWeylBound.TernaryThetaAffineProjectedCoordinateGradient
