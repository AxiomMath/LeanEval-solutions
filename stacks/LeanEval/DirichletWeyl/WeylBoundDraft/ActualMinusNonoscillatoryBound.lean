module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualScaledMinusPhaseBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourierProfileJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusFourierNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualMinusNonoscillatoryBound
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile RescaledMinusFourierProfile RescaledMinusFourierProfileJets
open FourierProfileMinusKernel
open scoped ContDiff

/-- The literal sampled minus contribution with its original principal term retained. -/
def minusResidual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ) (Ψ : FourSpace → ℝ) : ℂ :=
  (∑' v : GlobalHSeries.Index, HActualMellin.sampledMinus χ T d k e
    (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ) v) -
    ((2*π:ℝ)^4:ℂ)⁻¹*(∫ t : FourSpace,
      verticalSpectrum (HActualMellin.minusWeight χ T d k e
        (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) (fun _ => 2) t*
        DualAllPrimes.principal χ (verticalLine (fun _ => 2) t))

theorem abs_realSigns (e : Signs) (i : Fin 3) : |HActualMellin.realSigns e i| = 1 := by
  simp only [HActualMellin.realSigns,SignedPoissonMellin.sign]
  split <;> norm_num

theorem abs_phaseSign (e : Signs) : |HActualMellin.phaseSign e| = 1 := by
  simp only [HActualMellin.phaseSign,abs_mul,abs_realSigns,mul_one]

/-- Genuine nonoscillatory minus residual estimate: all Fourier-profile derivatives
are proved from the actual integral, leaving only seven cutoff derivatives. -/
theorem exists_residual_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {Adec ε : ℝ} (hAdec : 0 < Adec) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖minusResidual χ T d k e M C Ψ‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
          T^3*decay Adec T (NormalizedMinusEstimate.argumentScale k C)*
          (height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i)/(q:ℝ))^(1/2+ε)*(q:ℝ)^(3/2+ε)*
          (1+2*π*((∏ i, M i)/C))^(1/2+ε) := by
  obtain ⟨D,hD,hdual⟩ := ActualScaledMinusPhaseBound.exists_minus_residual_bound hA hprime (1/2+ε) ε
    (by linarith) hε hε1 (fun _ => 1/2) (fun _ => 2) (by norm_num) (by norm_num)
    (isCompact_singleton (x := (fun _ : Fin 4 => (1/2:ℝ)+ε)))
  obtain ⟨B,hB,hjets⟩ := exists_bareMinus_sign_jet_bound hAdec 7
  refine ⟨D*B,mul_pos hD hB,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  have hX : 0 < NormalizedMinusEstimate.argumentScale k C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  have hheight : 0 ≤ height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C) := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [height,derivativeScale]
    nlinarith
  have hΨcs : Function.support (fun z => (Ψ z : ℂ)) ⊆ FourierProfileGeometry.box := by
    intro z hz
    exact hs (by simpa using hz)
  have hj := hjets χ T d k M C hT hd hC (HActualMellin.realSigns e)
    (fun i => (abs_realSigns e i).le) (fun z => (Ψ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hΨ)
    hΨcs J hJ hΨJ
  have hb := hdual q hq χ hχ T d (by linarith) hd k e (physicalScales q M C)
    (physicalScales_pos hM hC) Ψ hΨ hs (fun _ => 2) (fun _ => 1/2+ε) (by norm_num)
    (mem_singleton _) (fun _ => le_rfl)
    (B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
      T^3*decay Adec T (NormalizedMinusEstimate.argumentScale k C)*
      (height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7)
    (by positivity) (fun j hj' z _ => hj j hj' z)
  rw [PhysicalPhaseParameters.product_scale_powers hM hC,
    show (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C) = -(2*π*HActualMellin.phaseSign e*((∏ i, M i)/C)) by
      rw [show 2*π*(-HActualMellin.phaseSign e)/(q:ℝ) = -(2*π*HActualMellin.phaseSign e/(q:ℝ)) by ring,neg_mul,PhysicalPhaseParameters.normalized_phase M hC.ne'],
    abs_neg,abs_mul,abs_mul,abs_phaseSign,mul_one,
    abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_of_pos (div_pos (Finset.prod_pos (fun i _ => hM i)) hC)] at hb
  change ‖minusResidual χ T d k e M C Ψ‖ ≤ _ at hb
  convert hb using 1
  ring

/-- The actual q*C² normalized residual, with every epsilon scale factor retained. -/
theorem exists_normalized_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {Adec ε : ℝ} (hAdec : 0 < Adec) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖minusResidual χ T d k e M C Ψ‖/((q:ℝ)*C^2) ≤
        K*J*(T^3*(NormalizedMinusEstimate.argumentScale k C)*decay Adec T (NormalizedMinusEstimate.argumentScale k C)*
          Real.sqrt ((∏ i, M i)/C)*Real.sqrt (1+(∏ i, M i)/C)*
          (height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i))^ε*(1+(∏ i, M i)/C)^ε) := by
  obtain ⟨D,hD,hb⟩ := exists_residual_bound hA hprime hAdec hε hε1
  refine ⟨D*(1+2*π)^(1/2+ε),by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  let X := NormalizedMinusEstimate.argumentScale k C
  let P := (∏ i, M i)/C
  let S := C*(∏ i, M i)
  let H := height T X (frequencyScale k M C)
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hP : 0 < P := div_pos (Finset.prod_pos (fun i _ => hM i)) hC
  have hS : 0 < S := mul_pos hC (Finset.prod_pos (fun i _ => hM i))
  have hdec := (decay_pos Adec (by linarith : 0 < T) hX).le
  have hH : 0 ≤ H := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [H,height,derivativeScale]
    nlinarith
  have hCX : C*X = Real.sqrt (NormalizedMinusEstimate.volumeScale k) := by
    dsimp [X,NormalizedMinusEstimate.argumentScale]
    field_simp
  have hCP : C^2*P = S := by dsimp [P,S]; field_simp
  have hn := MinusFourierNormalization.block_coefficient_identity hq0 hC hX hP (1/2) ε
  norm_num only [show (1-2*(1/2):ℝ)=0 by norm_num,show (2-2*(1/2):ℝ)=1 by norm_num,Real.rpow_zero,Real.rpow_one,mul_one] at hn
  rw [hCX,hCP] at hn
  have hp : (1+2*π*P)^(1/2+ε) ≤ (1+2*π)^(1/2+ε)*Real.sqrt (1+P)*(1+P)^ε := by
    calc
      _ ≤ ((1+2*π)*(1+P))^(1/2+ε) := Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_add (by positivity : 0 < 1+P),← Real.sqrt_eq_rpow]; ring
  have h := div_le_div_of_nonneg_right
    (hb q hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ)
    (show 0 ≤ (q:ℝ)*C^2 by positivity)
  calc
    _ ≤ D*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*T^3*decay Adec T X*H^7*
        (S/(q:ℝ))^(1/2+ε)*(q:ℝ)^(3/2+ε)*(1+2*π*P)^(1/2+ε)/((q:ℝ)*C^2) := h
    _ = (D*J*T^3*decay Adec T X*H^7*(1+2*π*P)^(1/2+ε))*
        (Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(S/(q:ℝ))^(1/2+ε)*(q:ℝ)^(3/2+ε)/((q:ℝ)*C^2)) := by ring
    _ = (D*J*T^3*decay Adec T X*H^7*(1+2*π*P)^(1/2+ε))*(X*Real.sqrt P*S^ε) := by rw [hn]
    _ ≤ (D*J*T^3*decay Adec T X*H^7*((1+2*π)^(1/2+ε)*Real.sqrt (1+P)*(1+P)^ε))*(X*Real.sqrt P*S^ε) := by gcongr
    _ = _ := by dsimp [X,P,S,H]; ring

end DirichletWeylBound.ActualMinusNonoscillatoryBound
