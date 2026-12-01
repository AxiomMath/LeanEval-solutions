module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.KernelZJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ParamIntegralDeriv
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedKernelDifferential
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedInverseConvergence

set_option maxSynthPendingDepth 3

/-!
# Differentiation under the integral of the cusp-conjugated kernel integral

For `σ ∈ SL₂(ℤ)` we differentiate `x ↦ ∫_{fdo} c(τ) · Θ_r(σ x, τ) dτ` (in `ℂ`-coordinates) under the
integral sign, using the uniform `z`-jet bounds of the projected theta kernel.
-/

@[expose] public section

namespace DirichletWeylBound.POS
open MeasureTheory Metric Set Filter UpperHalfPlane
open scoped Topology MatrixGroups

/-- The real-linear derivative of the Möbius map `x ↦ σ x`. -/
noncomputable def mobDeriv (σ : SL(2,ℤ)) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ (1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2)).restrictScalars
      ℝ

theorem mobius_mem_upper' (σ : SL(2,ℤ)) {x : ℂ} (hx : x ∈ CompactPoincareSeries.upper) :
    PoincareSeries.mobius σ x ∈ CompactPoincareSeries.upper := by
  have := MobiusLaplacian.coe_mobius σ ⟨x, hx⟩
  change 0 < (PoincareSeries.mobius σ x).im
  rw [show PoincareSeries.mobius σ x = ((σ • (⟨x, hx⟩ : ℍ) : ℍ) : ℂ) from this]
  exact (σ • (⟨x, hx⟩ : ℍ)).im_pos

theorem fderiv_comp_mobius (σ : SL(2,ℤ)) (f : ℂ → ℂ) {x : ℂ} (hx : x ∈ CompactPoincareSeries.upper)
    (hf : DifferentiableAt ℝ f (PoincareSeries.mobius σ x)) :
    fderiv ℝ (f ∘ PoincareSeries.mobius σ) x = (fderiv ℝ f (PoincareSeries.mobius σ x)).comp
        (mobDeriv σ x) := by
  have hm := MobiusLaplacian.hasDerivAt_mobius σ hx
  exact (hf.hasFDerivAt.comp x (hm.hasFDerivAt.restrictScalars ℝ)).fderiv

theorem norm_mobDeriv_le (σ : SL(2,ℤ)) (x : ℂ) :
    ‖mobDeriv σ x‖ ≤ ‖1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [mobDeriv, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, norm_mul]
  linarith

theorem norm_comp_mobDeriv_le (σ : SL(2,ℤ)) (x : ℂ) (A : ℂ →L[ℝ] ℂ) :
    ‖A.comp (mobDeriv σ x)‖ ≤ ‖A‖ * ‖1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_mobDeriv_le σ x) (norm_nonneg _))

/-- **Differentiation under the integral sign for the cusp-conjugated kernel integral.** -/
theorem hasFDerivAt_kernel_integral_mobius (b : Bool) (N : ℕ) [NeZero N]
    (r : TernaryThetaRectangularDiscriminant.Residues (TernaryThetaAffineCoordinates.width N)
      (TernaryThetaAffineCoordinates.period N))
    (σ : SL(2,ℤ)) (c : ℍ → ℂ) (hc : Continuous c)
    (hrap : ∀ m : ℕ, ∃ C : ℝ, ∀ τ : ℍ, 1/2 ≤ τ.im → τ.im ^ m * ‖c τ‖ ≤ C)
    {x₀ : ℂ} (hx₀ : x₀ ∈ CompactPoincareSeries.upper) :
    HasFDerivAt (fun x : ℂ => ∫ τ in ModularGroup.fdo, c τ •
        CompactQuotientGreen.coord (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b
            N r p τ)
          (PoincareSeries.mobius σ x))
      (∫ τ in ModularGroup.fdo, c τ • fderiv ℝ (fun x : ℂ => CompactQuotientGreen.coord
          (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b N r p τ)
          (PoincareSeries.mobius σ x)) x₀) x₀ ∧
    IntegrableOn (fun τ : ℍ => c τ • fderiv ℝ (fun x : ℂ => CompactQuotientGreen.coord
          (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b N r p τ)
          (PoincareSeries.mobius σ x)) x₀) ModularGroup.fdo := by
  have hup : IsOpen CompactPoincareSeries.upper := isOpen_lt continuous_const Complex.continuous_im
  set kc : ℍ → ℂ → ℂ := fun τ => CompactQuotientGreen.coord
    (fun p => TernaryThetaAffineProjectedKernelDifferential.kernel b N r p τ) with hkc
  have hsm : ∀ τ : ℍ, ContDiffOn ℝ 1 (kc τ) CompactPoincareSeries.upper := fun τ =>
    (TernaryThetaAffineProjectedKernelDifferential.smooth b N r τ).of_le (by exact_mod_cast le_top)
  have hdn : ∀ τ : ℍ, ∀ x ∈ CompactPoincareSeries.upper,
      DifferentiableAt ℝ (fun x => kc τ (PoincareSeries.mobius σ x)) x := by
    intro τ x hx
    have h1 : DifferentiableAt ℝ (kc τ) (PoincareSeries.mobius σ x) :=
      ((hsm τ).contDiffAt (hup.mem_nhds (mobius_mem_upper' σ hx))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (PoincareSeries.mobius σ) x :=
      ((MobiusLaplacian.hasDerivAt_mobius σ hx).differentiableAt).restrictScalars ℝ
    exact h1.comp x h2
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.1 hup x₀ hx₀
  have hKc : IsCompact (Metric.closedBall x₀ (ε0/2)) := isCompact_closedBall _ _
  have hKs : Metric.closedBall x₀ (ε0/2) ⊆ CompactPoincareSeries.upper :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hmc : ContinuousOn (PoincareSeries.mobius σ) (Metric.closedBall x₀ (ε0/2)) := fun x hx =>
    ((MobiusLaplacian.smooth_mobius σ (hKs hx) (k := 0)).continuousAt).continuousWithinAt
  have hK'c : IsCompact (PoincareSeries.mobius σ '' Metric.closedBall x₀ (ε0/2)) :=
    hKc.image_of_continuousOn hmc
  have hK's : PoincareSeries.mobius σ '' Metric.closedBall x₀ (ε0/2) ⊆ CompactPoincareSeries.upper
      := by
    rintro _ ⟨x, hx, rfl⟩; exact mobius_mem_upper' σ (hKs hx)
  obtain ⟨C0, hC0, h0⟩ := KernelZJet.kernel_zjet_bound_gen b N r 0 hK'c hK's
  obtain ⟨C1, hC1, h1⟩ := KernelZJet.kernel_zjet_bound_gen b N r 1 hK'c hK's
  have hDc : ContinuousOn (fun x : ℂ => ‖1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2‖)
      (Metric.closedBall x₀ (ε0/2)) := by
    refine ContinuousOn.norm (continuousOn_const.div (by fun_prop) fun x hx => ?_)
    exact pow_ne_zero _ (PoincareSeries.denominator_ne_zero σ ⟨x, hKs hx⟩)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hDc
  obtain ⟨C2, hC2⟩ := hrap 2
  obtain ⟨C3, hC3⟩ := hrap 3
  have hmeas : ∀ x ∈ CompactPoincareSeries.upper, AEStronglyMeasurable
      (fun τ : ℍ => c τ • kc τ (PoincareSeries.mobius σ x)) (volume.restrict ModularGroup.fdo) := by
    intro x hx
    refine Continuous.aestronglyMeasurable (hc.smul ?_)
    exact (TernaryThetaAffineProjectedDoubleIntegral.continuous_kernel b N r).comp
      (f := fun τ : ℍ => (UpperHalfPlane.ofComplex (PoincareSeries.mobius σ x), τ))
      (continuous_const.prodMk continuous_id)
  have hdiff : ∀ᵐ τ ∂(volume.restrict ModularGroup.fdo), ∀ x ∈ CompactPoincareSeries.upper,
      DifferentiableAt ℝ (fun x => c τ • kc τ (PoincareSeries.mobius σ x)) x :=
    Filter.Eventually.of_forall fun τ x hx => (hdn τ x hx).const_smul (c τ)
  have hbd1 : IntegrableOn (fun _ : ℍ => C1 * B * C3) ModularGroup.fdo :=
    integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne
  have hbd0 : IntegrableOn (fun _ : ℍ => C0 * C2) ModularGroup.fdo :=
    integrableOn_const HyperbolicQuotient.volume_fdo_lt_top.ne
  have hball' : Metric.ball x₀ (ε0/2) ⊆ Metric.closedBall x₀ (ε0/2) := Metric.ball_subset_closedBall
  have hb0 : ∀ᵐ τ ∂(volume.restrict ModularGroup.fdo), ∀ x ∈ Metric.ball x₀ (ε0/2),
      ‖c τ • kc τ (PoincareSeries.mobius σ x)‖ ≤ C0 * C2 := by
    filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ x hx
    have hy := RapidPeterssonPairing.fdo_height hτ
    have e0 := h0 τ hy (PoincareSeries.mobius σ x) ⟨x, hball' hx, rfl⟩
    rw [norm_iteratedFDeriv_zero] at e0
    have e2 := hC2 τ hy
    rw [norm_smul]
    calc ‖c τ‖ * ‖kc τ (PoincareSeries.mobius σ x)‖ ≤ ‖c τ‖ * (C0 * τ.im ^ (0 + 2)) := by gcongr
      _ = C0 * (τ.im ^ 2 * ‖c τ‖) := by ring
      _ ≤ C0 * C2 := by gcongr
  have hb1 : ∀ᵐ τ ∂(volume.restrict ModularGroup.fdo), ∀ x ∈ Metric.ball x₀ (ε0/2),
      ‖fderiv ℝ (fun x => c τ • kc τ (PoincareSeries.mobius σ x)) x‖ ≤ C1 * B * C3 := by
    filter_upwards [ae_restrict_mem ModularGroup.isOpen_fdo.measurableSet] with τ hτ x hx
    have hy := RapidPeterssonPairing.fdo_height hτ
    have hxu : x ∈ CompactPoincareSeries.upper := hKs (hball' hx)
    have e1 := h1 τ hy (PoincareSeries.mobius σ x) ⟨x, hball' hx, rfl⟩
    rw [norm_iteratedFDeriv_one] at e1
    have e3 := hC3 τ hy
    have eB : ‖1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2‖ ≤ B := by
      simpa only [norm_norm] using hB x (hball' hx)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans eB
    have hf : DifferentiableAt ℝ (kc τ) (PoincareSeries.mobius σ x) :=
      ((hsm τ).contDiffAt (hup.mem_nhds (mobius_mem_upper' σ hxu))).differentiableAt (by simp)
    have e : fderiv ℝ (fun x => c τ • kc τ (PoincareSeries.mobius σ x)) x =
        c τ • fderiv ℝ (fun x => kc τ (PoincareSeries.mobius σ x)) x := fderiv_const_smul (hdn τ x
            hxu) (c τ)
    rw [e, norm_smul]
    have hcomp : fderiv ℝ (fun x => kc τ (PoincareSeries.mobius σ x)) x =
        (fderiv ℝ (kc τ) (PoincareSeries.mobius σ x)).comp (mobDeriv σ x) :=
      fderiv_comp_mobius σ (kc τ) hxu hf
    rw [hcomp]
    have n1 := norm_comp_mobDeriv_le σ x (fderiv ℝ (kc τ) (PoincareSeries.mobius σ x))
    have hτ3 : 0 ≤ τ.im ^ 3 := by positivity
    calc ‖c τ‖ * ‖(fderiv ℝ (kc τ) (PoincareSeries.mobius σ x)).comp (mobDeriv σ x)‖
        ≤ ‖c τ‖ * (‖fderiv ℝ (kc τ) (PoincareSeries.mobius σ x)‖ *
            ‖1 / ((σ 1 0 : ℂ) * x + (σ 1 1 : ℂ)) ^ 2‖) := by gcongr
      _ ≤ ‖c τ‖ * ((C1 * τ.im ^ (1 + 2)) * B) := by gcongr

      _ = C1 * B * (τ.im ^ 3 * ‖c τ‖) := by ring
      _ ≤ C1 * B * C3 := by gcongr
  obtain ⟨hd, hdi⟩ := hasFDerivAt_integral_of_bound (μ := volume.restrict ModularGroup.fdo) hup
    (f := fun x τ => c τ • kc τ (PoincareSeries.mobius σ x)) hmeas hdiff hx₀ (ε := ε0/2) (by
        positivity)
    ((Metric.ball_subset_ball (by linarith)).trans hball) (fun _ => C0 * C2) (fun _ => C1 * B * C3)
    hbd0 hbd1 hb0 hb1
  have hint : (∫ τ in ModularGroup.fdo, fderiv ℝ (fun x => c τ • kc τ (PoincareSeries.mobius σ x))
      x₀) =
      ∫ τ in ModularGroup.fdo, c τ • fderiv ℝ (fun x => kc τ (PoincareSeries.mobius σ x)) x₀ :=
    integral_congr_ae (Filter.Eventually.of_forall fun τ => fderiv_const_smul (hdn τ x₀ hx₀) (c τ))
  rw [hint] at hd
  refine ⟨hd, ?_⟩
  refine hdi.congr (Filter.Eventually.of_forall fun τ => ?_)
  exact fderiv_const_smul (hdn τ x₀ hx₀) (c τ)

end DirichletWeylBound.POS
