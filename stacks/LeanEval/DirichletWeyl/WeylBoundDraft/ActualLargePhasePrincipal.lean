module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LargePhasePrincipalResidues
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrincipalNonoscillatory
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPrincipalResidues

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualLargePhasePrincipal
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory LargePhasePrincipalResidues
open ActualMinusNonoscillatoryBound (abs_realSigns abs_phaseSign)
open scoped ContDiff

/-- The literal plus principal integral on the shifted line, retaining its original coefficient. -/
def plusShifted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C c : ℝ) (Ψ : FourSpace → ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*shiftedPrincipal χ (HActualMellin.plusWeight χ T d k e
    (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c

/-- Exact plus remainder identity, with every nonempty residue retained. -/
theorem plus_difference_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C c : ℝ}
    (hM : ∀ i, 0 < M i) (hC : 0 < C) (hc : 0 < c) (hc' : c < 1/2)
    {Ψ : FourSpace → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    plusPrincipal χ T d k e M C Ψ - plusShifted χ T d k e M C c Ψ =
      ((2*π:ℝ)^4:ℂ)⁻¹*nonemptyResidues χ (HActualMellin.plusWeight χ T d k e
        (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c := by
  have hcut := ActualScaledPhaseBound.contDiff_cutoff (physicalScales q M C) hΨ
  have hlow : ∀ i, 0 < physicalScales q M C i*(1/2:ℝ) := fun i =>
    mul_pos (physicalScales_pos hM hC i) (by norm_num)
  have hsup := ActualScaledPhaseBound.support_cutoff (physicalScales q M C) (physicalScales_pos hM hC) hs
  unfold plusPrincipal plusShifted
  rw [ActualPrincipalLines.plus_integral_eq hq χ hχ hT hd k e hcut hlow hsup
    (fun _ => 2) (fun _ => 1+c) (by norm_num) (by intro i; linarith)]
  rw [LargePhasePrincipalResidues.full_expansion (f := HActualMellin.plusWeight χ T d k e
      (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) hq χ hχ
    (JointModulusMellin.contDiff_plusWeight χ hT hd k _ _ hcut hlow hsup) hlow
    ((JointModulusMellin.support_plusWeight χ T d k _ _ _).trans hsup) hc hc']
  ring

/-- The literal minus principal integral on the shifted line, retaining its original coefficient. -/
def minusShifted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C c : ℝ) (Ψ : FourSpace → ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*shiftedPrincipal χ (HActualMellin.minusWeight χ T d k e
    (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c

/-- Exact minus remainder identity, with every nonempty residue retained. -/
theorem minus_difference_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C c : ℝ}
    (hM : ∀ i, 0 < M i) (hC : 0 < C) (hc : 0 < c) (hc' : c < 1/2)
    {Ψ : FourSpace → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hs : Function.support Ψ ⊆ FourierProfileGeometry.box) :
    minusPrincipal χ T d k e M C Ψ - minusShifted χ T d k e M C c Ψ =
      ((2*π:ℝ)^4:ℂ)⁻¹*nonemptyResidues χ (HActualMellin.minusWeight χ T d k e
        (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c := by
  have hcut := ActualScaledPhaseBound.contDiff_cutoff (physicalScales q M C) hΨ
  have hlow : ∀ i, 0 < physicalScales q M C i*(1/2:ℝ) := fun i =>
    mul_pos (physicalScales_pos hM hC i) (by norm_num)
  have hsup := ActualScaledPhaseBound.support_cutoff (physicalScales q M C) (physicalScales_pos hM hC) hs
  unfold minusPrincipal minusShifted
  rw [ActualPrincipalLines.minus_integral_eq hq χ hχ hT hd k e hcut hlow hsup
    (fun _ => 2) (fun _ => 1+c) (by norm_num) (by intro i; linarith)]
  rw [LargePhasePrincipalResidues.full_expansion (f := HActualMellin.minusWeight χ T d k e
      (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) hq χ hχ
    (JointModulusMellin.contDiff_minusWeight χ hT hd k _ _ hcut hlow hsup) hlow
    ((JointModulusMellin.support_minusWeight χ T d k _ _ _).trans hsup) hc hc']
  ring

/-- Arbitrary phase decay of the actual plus nonempty principal residues, with the exact profile cost. -/
theorem exists_plus_bound (N : ℕ) {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → 1 ≤ 2*π*((∏ i, M i)/C) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ N+15, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      (2*π*((∏ i, M i)/C))^N*‖plusPrincipal χ T d k e M C Ψ - plusShifted χ T d k e M C c Ψ‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*(RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15)*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε) := by
  obtain ⟨D,hD,hdual⟩ := LargePhasePrincipalResidues.exists_bound N c ε hc hc' hε
    (fun _ => 1/2) (fun _ => 2) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hjets⟩ := RescaledFourierProfileJets.exists_barePlus_sign_jet_bound hδ hδ1 (N+15)
  let coeff : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  refine ⟨(1+‖coeff‖)*D*B,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ
  have hMp : 0 < ∏ i, M i := Finset.prod_pos (fun i _ => hM i)
  have hX : 0 < NormalizedMinusEstimate.argumentScale k C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hheight : 0 ≤ RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C) := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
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
  have hphase : |(2*π*HActualMellin.phaseSign e/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C)| = 2*π*((∏ i, M i)/C) := by
    rw [PhysicalPhaseParameters.normalized_phase M hC.ne']
    rw [abs_mul,abs_mul,abs_phaseSign,mul_one,abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_of_pos (div_pos hMp hC)]
  have hb := hdual q hq χ hχ (physicalScales q M C) (physicalScales_pos hM hC) G hG hGs
    (B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*(RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15)) (by positivity) (fun j hj' z _ => hj j hj' z) (2*π*HActualMellin.phaseSign e/(q:ℝ)) (by simpa only [hphase] using hP)
  rw [← ActualScaledPhaseBound.plusWeight_eq χ T d k e (physicalScales q M C) (physicalScales_pos hM hC) Ψ,hphase] at hb
  rw [plus_difference_eq hq χ hχ (by linarith) hd k e hM hC hc hc' hΨ hs,norm_mul]
  calc
    _ = ‖coeff‖*((2*π*((∏ i, M i)/C))^N*‖nonemptyResidues χ
        (HActualMellin.plusWeight χ T d k e (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c‖) := by ring
    _ ≤ ‖coeff‖*(D*(B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*(RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15))*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ (1+‖coeff‖)*(D*(B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^(1+2*δ)*(RescaledFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15))*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)) := by
      have henv := (scaleEnvelope_pos (physicalScales_pos (q := q) hM hC) c).le
      apply mul_le_mul_of_nonneg_right (by linarith [norm_nonneg coeff])
      positivity
    _ = _ := by ring

/-- Arbitrary phase decay of the actual minus nonempty principal residues, with the exact profile cost. -/
theorem exists_minus_bound (N : ℕ) {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → 1 ≤ 2*π*((∏ i, M i)/C) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ N+15, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      (2*π*((∏ i, M i)/C))^N*‖minusPrincipal χ T d k e M C Ψ - minusShifted χ T d k e M C c Ψ‖ ≤
        K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*(RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15)*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε) := by
  obtain ⟨D,hD,hdual⟩ := LargePhasePrincipalResidues.exists_bound N c ε hc hc' hε
    (fun _ => 1/2) (fun _ => 2) (by norm_num) (by norm_num)
  obtain ⟨B,hB,hjets⟩ := RescaledMinusFourierNearJets.exists_bareMinus_sign_jet_bound hδ hδ1 (Adec := 1) (by norm_num) (N+15)
  let coeff : ℂ := ((2*π:ℝ)^4:ℂ)⁻¹
  refine ⟨(1+‖coeff‖)*D*B,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ
  have hMp : 0 < ∏ i, M i := Finset.prod_pos (fun i _ => hM i)
  have hX : 0 < NormalizedMinusEstimate.argumentScale k C :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hheight : 0 ≤ RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C) := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    positivity
  have hdec := (FourierProfileMinusKernel.decay_pos 1 (by linarith : 0 < T) hX).le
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
  have hphase : |(2*π*(-HActualMellin.phaseSign e)/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C)| = 2*π*((∏ i, M i)/C) := by
    rw [show (2*π*(-HActualMellin.phaseSign e)/(q:ℝ))*CubicPhaseScaling.ratioScale (physicalScales q M C) =
        -(2*π*HActualMellin.phaseSign e*((∏ i, M i)/C)) by
      rw [show 2*π*(-HActualMellin.phaseSign e)/(q:ℝ) = -(2*π*HActualMellin.phaseSign e/(q:ℝ)) by ring,
        neg_mul,PhysicalPhaseParameters.normalized_phase M hC.ne'],abs_neg]
    rw [abs_mul,abs_mul,abs_phaseSign,mul_one,abs_of_nonneg (by positivity : 0 ≤ 2*π),abs_of_pos (div_pos hMp hC)]
  have hb := hdual q hq χ hχ (physicalScales q M C) (physicalScales_pos hM hC) G hG hGs
    (B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*(RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15)) (by positivity) (fun j hj' z _ => hj j hj' z) (2*π*(-HActualMellin.phaseSign e)/(q:ℝ)) (by simpa only [hphase] using hP)
  rw [← ActualScaledMinusPhaseBound.minusWeight_eq χ T d k e (physicalScales q M C) (physicalScales_pos hM hC) Ψ,hphase] at hb
  rw [minus_difference_eq hq χ hχ (by linarith) hd k e hM hC hc hc' hΨ hs,norm_mul]
  calc
    _ = ‖coeff‖*((2*π*((∏ i, M i)/C))^N*‖nonemptyResidues χ
        (HActualMellin.minusWeight χ T d k e (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) c‖) := by ring
    _ ≤ ‖coeff‖*(D*(B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*(RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15))*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ (1+‖coeff‖)*(D*(B*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*(NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*FourierProfileMinusKernel.decay 1 T (NormalizedMinusEstimate.argumentScale k C)*(RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15))*scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)) := by
      have henv := (scaleEnvelope_pos (physicalScales_pos (q := q) hM hC) c).le
      apply mul_le_mul_of_nonneg_right (by linarith [norm_nonneg coeff])
      positivity
    _ = _ := by ring

/-- Every actual residue stratum is integrable, including the retained empty stratum. -/
theorem integrable_actual_strata {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T d : ℝ} (hT : 0 < T) (hd : 0 < d)
    (k : DyadicSeries.Scale) (e : Signs) {M : Fin 3 → ℝ} {C c : ℝ}
    (hM : ∀ i, 0 < M i) (hC : 0 < C) (hc : 0 < c) (hc' : c < 1/2)
    {Ψ : FourSpace → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hs : Function.support Ψ ⊆ FourierProfileGeometry.box)
    (S : Finset (Fin 4)) :
    Integrable (PrincipalResidueStrata.integrand χ (HActualMellin.plusWeight χ T d k e
      (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) S (fun _ => 1-c)) ∧
    Integrable (PrincipalResidueStrata.integrand χ (HActualMellin.minusWeight χ T d k e
      (ActualScaledPhaseBound.cutoff (physicalScales q M C) Ψ)) S (fun _ => 1-c)) := by
  have hcut := ActualScaledPhaseBound.contDiff_cutoff (physicalScales q M C) hΨ
  have hlow : ∀ i, 0 < physicalScales q M C i*(1/2:ℝ) := fun i =>
    mul_pos (physicalScales_pos hM hC i) (by norm_num)
  have hsup := ActualScaledPhaseBound.support_cutoff (physicalScales q M C) (physicalScales_pos hM hC) hs
  have he : PrincipalResidueExpansion.sides c ∅ = (fun _ => 1-c) := by
    funext i
    simp [PrincipalResidueExpansion.sides]
  constructor
  · simpa only [he] using
      ActualPrincipalResidues.integrable_plus_stratum hq χ hχ hT hd k e hcut hlow hsup hc hc' S ∅
  · simpa only [he] using
      ActualPrincipalResidues.integrable_minus_stratum hq χ hχ hT hd k e hcut hlow hsup hc hc' S ∅

end DirichletWeylBound.ActualLargePhasePrincipal
