module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualLargePhasePrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.LargePhaseSeparation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualLargePhaseSeparated
open Complex Real MeasureTheory Set ProductMellin HOctantPoisson
open RescaledFourierProfile ActualPrincipalNonoscillatory ActualLargePhasePrincipal LargePhasePrincipalResidues
open scoped ContDiff

/-- Both actual principal remainders obey one common true-height bound. -/
theorem exists_bound (N : ℕ) {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → 1 ≤ 2*π*((∏ i, M i)/C) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ N+15, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      let B := K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
        (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*
        (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^(N+15)*
        scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)
      (2*π*((∏ i, M i)/C))^N*‖plusPrincipal χ T d k e M C Ψ - plusShifted χ T d k e M C c Ψ‖ ≤ B ∧
      (2*π*((∏ i, M i)/C))^N*‖minusPrincipal χ T d k e M C Ψ - minusShifted χ T d k e M C c Ψ‖ ≤ B := by
  obtain ⟨Kp,hKp,hplus⟩ := ActualLargePhasePrincipal.exists_plus_bound N hδ hδ1 hc hc' hε
  obtain ⟨Km,hKm,hminus⟩ := ActualLargePhasePrincipal.exists_minus_bound N hδ hδ1 hc hc' hε
  refine ⟨Kp+Km,by positivity,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ
  dsimp only
  let X := NormalizedMinusEstimate.argumentScale k C
  let Hp := RescaledFourierProfileJets.height T X (frequencyScale k M C)
  let Hm := RescaledMinusFourierProfileJets.height T X (frequencyScale k M C)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hT0 : 0 < T := by linarith
  have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hHp : 0 ≤ Hp := by dsimp [Hp,RescaledFourierProfileJets.height]; linarith
  have hHm : 0 ≤ Hm := by dsimp [Hm,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]; positivity
  have hheight : Hp ≤ Hm := by
    dsimp [Hp,Hm,RescaledFourierProfileJets.height,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    nlinarith
  have hpower : T^(1+2*δ) ≤ T^3 := by
    calc
      _ ≤ T^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = _ := Real.rpow_natCast T 3
  have henv := (scaleEnvelope_pos (physicalScales_pos (q := q) hM hC) c).le
  have hdec0 := (FourierProfileMinusKernel.decay_pos 1 hT0 hX).le
  have hdec : FourierProfileMinusKernel.decay 1 T X ≤ 1 := by
    change (1+X/(2*T))^(-(1:ℝ)) ≤ 1
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have hx : 0 ≤ X/(2*T) := by positivity
      linarith
    · norm_num
  constructor
  · apply (hplus q hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ).trans
    change Kp*J*_*X^(1-2*δ)*T^(1+2*δ)*Hp^(N+15)*_*_ ≤ (Kp+Km)*J*_*X^(1-2*δ)*T^3*Hm^(N+15)*_*_
    gcongr
    linarith
  · apply (hminus q hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ).trans
    calc
      _ ≤ (Kp+Km)*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*X^(1-2*δ)*T^3*1*Hm^(N+15)*
          scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε) := by
        gcongr
        linarith
      _ = _ := by ring

/-- An explicit separated regime leaves arbitrary phase decay with only fifteen true-height powers.
The shifted four-dimensional integrals remain in plusShifted and minusShifted. -/
theorem exists_separated_bound (A : ℕ) {δ c ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hc : 0 < c) (hc' : c < 1/2) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ T d : ℝ, 1 ≤ T → 0 < d →
      ∀ (k : DyadicSeries.Scale) (e : Signs) (M : Fin 3 → ℝ) (C : ℝ),
      (∀ i, 0 < M i) → 0 < C → 1 ≤ 2*π*((∏ i, M i)/C) →
      (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^2 ≤
        2*π*((∏ i, M i)/C) →
      ∀ Ψ : FourSpace → ℝ, ContDiff ℝ ∞ Ψ → Function.support Ψ ⊆ FourierProfileGeometry.box →
      ∀ J : ℝ, 0 ≤ J → (∀ j ≤ 2*A+15, ∀ z ∈ FourierProfileGeometry.box,
        ‖iteratedFDeriv ℝ j (fun z => (Ψ z : ℂ)) z‖ ≤ J) →
      let B := K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*
        (NormalizedMinusEstimate.argumentScale k C)^(1-2*δ)*T^3*
        (RescaledMinusFourierProfileJets.height T (NormalizedMinusEstimate.argumentScale k C) (frequencyScale k M C))^15*
        scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)
      (2*π*((∏ i, M i)/C))^A*‖plusPrincipal χ T d k e M C Ψ - plusShifted χ T d k e M C c Ψ‖ ≤ B ∧
      (2*π*((∏ i, M i)/C))^A*‖minusPrincipal χ T d k e M C Ψ - minusShifted χ T d k e M C c Ψ‖ ≤ B := by
  obtain ⟨K,hK,hb⟩ := exists_bound (2*A) hδ hδ1 hc hc' hε
  refine ⟨K,hK,?_⟩
  intro q _ hq χ hχ T d hT hd k e M C hM hC hP hsep Ψ hΨ hs J hJ hΨJ
  dsimp only
  let X := NormalizedMinusEstimate.argumentScale k C
  let H := RescaledMinusFourierProfileJets.height T X (frequencyScale k M C)
  let D := K*J*Real.sqrt (NormalizedMinusEstimate.volumeScale k)*X^(1-2*δ)*T^3*
    scaleEnvelope (physicalScales q M C) c*(q:ℝ)^(c+ε)
  have hX : 0 < X := div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos k)) hC
  have hH : 0 ≤ H := by
    have hsum : 0 ≤ ∑ i : Fin 3, |frequencyScale k M C i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    dsimp [H,RescaledMinusFourierProfileJets.height,FourierProfileMinusKernel.derivativeScale]
    positivity
  have hD : 0 ≤ D := by
    have henv := (scaleEnvelope_pos (physicalScales_pos (q := q) hM hC) c).le
    dsimp [D]
    positivity
  have hR : 0 < 2*π*((∏ i, M i)/C) := by linarith
  obtain ⟨hp,hm⟩ := hb q hq χ hχ T d hT hd k e M C hM hC hP Ψ hΨ hs J hJ hΨJ
  have hcommon {z : ℝ} (hz : (2*π*((∏ i, M i)/C))^(2*A)*z ≤ D*H^(2*A+15)) :
      (2*π*((∏ i, M i)/C))^A*z ≤ D*H^15 := LargePhaseSeparation.bound A hR hH hD hsep hz
  constructor
  · have hp' : (2*π*((∏ i, M i)/C))^(2*A)*‖plusPrincipal χ T d k e M C Ψ-plusShifted χ T d k e M C c Ψ‖ ≤ D*H^(2*A+15) := by
      convert hp using 1; dsimp [D,H,X]; ring
    convert hcommon hp' using 1; dsimp [D,H,X]; ring
  · have hm' : (2*π*((∏ i, M i)/C))^(2*A)*‖minusPrincipal χ T d k e M C Ψ-minusShifted χ T d k e M C c Ψ‖ ≤ D*H^(2*A+15) := by
      convert hm using 1; dsimp [D,H,X]; ring
    convert hcommon hm' using 1; dsimp [D,H,X]; ring

end DirichletWeylBound.ActualLargePhaseSeparated
