module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedDoubleIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineVectorInverse

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence
open UpperHalfPlane Complex MeasureTheory
open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineSourceSpace
open TernaryThetaAffineProjectedRegularity TernaryThetaAffineProjectedKernelDifferential HalfPlaneRapidDecay

lemma raw_bound (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    (z : ℍ) {δ : ℝ} (hδ : 0 < δ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : ℍ, δ ≤ τ.im →
      ‖kernelJet odd N r z 0 0 (τ.re,τ.im)‖ ≤ B := by
  have h (s : Residues (width N) (period N)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, δ ≤ τ.im →
      (1:ℝ)*‖PlaneJetSeries.sumJet
        (TernaryThetaRectangularTauJets.jet odd (width N) (period N) s (TernaryThetaSelectedDilation.halfSource z))
          0 0 (τ.re,τ.im)‖ ≤ C := by
    obtain ⟨C,hC,t,hb⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound odd (width N) (period N) s hδ 0 0
    refine ⟨C*‖TernaryThetaHalfComponentIntegrability.evenKernel (width N) (period N) s z t‖,
      mul_nonneg hC (norm_nonneg _),?_⟩
    intro τ hτ
    simpa only [one_mul] using hb z (τ.re,τ.im) hτ
  choose B hB hb using h
  refine ⟨‖(Fintype.card (image N):ℂ)⁻¹‖ * ∑ g : image N, B (g.val r),
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun g _ => hB (g.val r))),?_⟩
  intro τ hτ
  change ‖(Fintype.card (image N):ℂ)⁻¹ * ∑ g : image N, _‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun g _ => by simpa only [one_mul] using hb (g.val r) τ hτ)

lemma component_integrable (odd : Bool) (N : ℕ) [NeZero N] (r : Residues (width N) (period N))
    (G : ℍ → ℂ) (hG : Continuous G) (hdG : Rapid G) (z : ℍ) :
    IntegrableOn (fun τ => (RapidPeterssonPairing.weight odd τ : ℂ)*star (G τ)*kernel odd N r z τ) ModularGroup.fdo := by
  obtain ⟨A,hA,ha⟩ := raw_bound odd N r z (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨B,hB,hb⟩ := hdG 1
  have hk : Continuous (fun τ => kernel odd N r z τ) :=
    (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel odd N r).comp
      (f := fun τ : ℍ => (z,τ)) (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun τ => (RapidPeterssonPairing.weight odd τ : ℂ)*star (G τ)*kernel odd N r z τ) :=
    ((Complex.continuous_ofReal.comp (RapidPeterssonPairing.continuous_weight odd)).mul hG.star).mul hk
  apply (integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne (C := A*B)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ
  have hv := RapidPeterssonPairing.fdo_height hτ
  rw [mul_right_comm (RapidPeterssonPairing.weight odd τ : ℂ),TernaryThetaAffineProjectedPairBounds.weighted_kernel,
    mul_assoc,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg τ.im_pos.le,norm_star]
  have hh := mul_le_mul (ha τ hv) (by simpa only [pow_one] using hb τ hv) (by positivity) hA
  nlinarith [hh]

end DirichletWeylBound.TernaryThetaAffineProjectedInverseConvergence
