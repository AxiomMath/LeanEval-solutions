module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalMeanPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualLargePhasePrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrincipalLines
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualScaledMinusPhaseBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledFourierProfileJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourierNearJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalPhaseParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualMinusNonoscillatoryBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualHalflinePrincipal
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualLargePhasePrincipal
open ActualMinusNonoscillatoryBound (abs_realSigns abs_phaseSign)
open scoped ContDiff

theorem exists_plus_bound {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖plusShifted χ T d k e M C c Ψ‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
          (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*
          (RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*
          (1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ) := by
  obtain ⟨D,hD,hdual⟩ := PrincipalMeanPhase.exists_fixed_box_bound c ε hc hc2 hε hε1 (fun _ => 1/2) (fun _ => 2) (by norm_num) (by norm_num)
  let coeff : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  obtain ⟨B,hB,hjets⟩ := RescaledFourierProfileJets.exists_barePlus_sign_jet_bound hδ hδ1 7
  refine ⟨(1+‖coeff‖)*D*B,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  have hMp : 0 < ∏ i, M i := Finset.prod_pos (fun i _ => hM i)
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hX : 0 < NormalizedMinusEstimate.argumentScale k C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hheight : 0 ≤ RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C) := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [RescaledFourierProfileJets.height]
    linarith
  have hΨcs : Function.support (fun z => (Ψ z : ℂ)) ⊆ FourierProfileGeometry.box := by
    intro z hz
    exact hs (by simpa using hz)
  have hj := hjets χ T d k M C hT hd hC (HActualMellin.realSigns e)
    (fun i => (abs_realSigns e i).le) (fun z => (Ψ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hΨ)
    hΨcs J hJ hΨJ
  let G := RescaledFourierProfile.barePlus χ T d k (HActualMellin.realSigns e) (physicalScales q M C) (fun z => (Ψ z : ℂ))
  have hG : ContDiff ℝ ∞ G := RescaledFourierProfile.contDiff_barePlus χ (by linarith) hd k _ _
    (physicalScales_pos hM hC) (Complex.ofRealCLM.contDiff.comp hΨ) (by norm_num) hΨcs
  have hGs : Function.support G ⊆ FourierProfileGeometry.box :=
    (RescaledFourierProfile.support_barePlus χ T d k _ _ _).trans hΨcs
  have hb := hdual q hq χ hχ (physicalScales q M C) (physicalScales_pos hM hC)
    G hG hGs (2*π*HActualMellin.phaseSign e/(q:ℝ))
    (B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
      (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*
      (RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7)
    (by positivity) (fun j hj' z _ => hj j hj' z)
  rw [← ActualScaledPhaseBound.plusWeight_eq χ T d k e (physicalScales q M C) (physicalScales_pos hM hC) Ψ] at hb
  rw [PhysicalPhaseParameters.product_scale_powers hM hC,
    PhysicalPhaseParameters.normalized_phase M hC.ne',abs_mul,abs_mul,abs_phaseSign,mul_one,
    abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_of_pos (div_pos (Finset.prod_pos (fun i _ => hM i)) hC)] at hb
  rw [plusShifted,LargePhasePrincipalResidues.shiftedPrincipal,norm_mul]
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg coeff)
  apply hm.trans
  calc
    _ ≤ (1+‖coeff‖)*(D*B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
      (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*
      (RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
      (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*(1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ)) := by
        have h := norm_nonneg coeff
        refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (show ‖coeff‖ ≤ 1+‖coeff‖ by linarith)
          (show 0 ≤ D*B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
          (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*
          (RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*(1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ) by positivity)).trans (le_of_eq (by ring)))
    _ = _ := by ring

theorem exists_minus_bound {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc2 : c < 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ →
      Function.support Ψ ⊆ FourierProfileGeometry.box → ∀ J : ℝ, 0 ≤ J →
      (∀ j ≤ 7, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      ‖minusShifted χ T d k e M C c Ψ‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
          (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*
          (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*
          (1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ) := by
  obtain ⟨D,hD,hdual⟩ := PrincipalMeanPhase.exists_fixed_box_bound c ε hc hc2 hε hε1 (fun _ => 1/2) (fun _ => 2) (by norm_num) (by norm_num)
  let coeff : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  obtain ⟨B,hB,hjets⟩ := RescaledMinusFourierNearJets.exists_bareMinus_sign_jet_bound hδ hδ1 (Adec := 1) (by norm_num) 7
  refine ⟨(1+‖coeff‖)*D*B,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC Ψ hΨ hs J hJ hΨJ
  have hMp : 0 < ∏ i, M i := Finset.prod_pos (fun i _ => hM i)
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hX : 0 < NormalizedMinusEstimate.argumentScale k C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hdec := (FourierProfileMinusKernel.decay_pos 1 (by linarith : 0 < T) hX).le
  have hheight : 0 ≤ RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C) := by
    have hs : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    nlinarith
  have hΨcs : Function.support (fun z => (Ψ z : ℂ)) ⊆ FourierProfileGeometry.box := by
    intro z hz
    exact hs (by simpa using hz)
  have hj := hjets χ T d k M C hT hd hC (HActualMellin.realSigns e)
    (fun i => (abs_realSigns e i).le) (fun z => (Ψ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hΨ)
    hΨcs J hJ hΨJ
  let G := RescaledMinusFourierProfile.bareMinus χ T d k (HActualMellin.realSigns e) (physicalScales q M C) (fun z => (Ψ z : ℂ))
  have hG : ContDiff ℝ ∞ G := RescaledMinusFourierProfile.contDiff_bareMinus χ (by linarith) hd k _ _
    (physicalScales_pos hM hC) (Complex.ofRealCLM.contDiff.comp hΨ) (by norm_num) hΨcs
  have hGs : Function.support G ⊆ FourierProfileGeometry.box :=
    (RescaledMinusFourierProfile.support_bareMinus χ T d k _ _ _).trans hΨcs
  have hb := hdual q hq χ hχ (physicalScales q M C) (physicalScales_pos hM hC)
    G hG hGs (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))
    (B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
      (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*
      (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7)
    (by positivity) (fun j hj' z _ => hj j hj' z)
  rw [← ActualScaledMinusPhaseBound.minusWeight_eq χ T d k e (physicalScales q M C) (physicalScales_pos hM hC) Ψ] at hb
  rw [PhysicalPhaseParameters.product_scale_powers hM hC,
    show (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C) = -(2*π*HActualMellin.phaseSign e*((∏ i, M i)/C)) by
      rw [show 2*π*(-HActualMellin.phaseSign e)/(q:ℝ) = -(2*π*HActualMellin.phaseSign e/(q:ℝ)) by ring,neg_mul,PhysicalPhaseParameters.normalized_phase M hC.ne'],
    abs_neg,abs_mul,abs_mul,abs_phaseSign,mul_one,
    abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_of_pos (div_pos (Finset.prod_pos (fun i _ => hM i)) hC)] at hb
  rw [minusShifted,LargePhasePrincipalResidues.shiftedPrincipal,norm_mul]
  have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg coeff)
  apply hm.trans
  calc
    _ ≤ (1+‖coeff‖)*(D*B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
      (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*
      (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
      (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*(1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ)) := by
        have h := norm_nonneg coeff
        refine (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (show ‖coeff‖ ≤ 1+‖coeff‖ by linarith)
          (show 0 ≤ D*B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
          (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*
          (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^7*
          (C*(∏ i, M i)/(q:ℝ))^(1-c)*(q:ℝ)^(c+ε)*(1+2*π*((∏ i, M i)/C))^(1/2+ε:ℝ) by positivity)).trans (le_of_eq (by ring)))
    _ = _ := by ring

end DirichletWeylBound.ActualHalflinePrincipal
