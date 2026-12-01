module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualLocalizedStationaryLoss

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SpectralStationaryLoss
open Complex Real MeasureTheory Set ProductMellin RescaledFourierProfile HOctantPoisson
open TriplePhaseStationaryDyadic (heightScale)
open StationaryCorrectionPhysical (parameters)
open scoped ContDiff

/-- The complete localized stationary main is bounded uniformly over every dyadic frequency center.
Outside the genuine compact center range the actual profile vanishes identically. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (R P : ℕ) (L : ℝ) (hL : 0≤L) {ε : ℝ} (hε : 0<ε) :
    ∃ η K : ℝ, 0<η ∧ η≤1 ∧ 0<K ∧
      ∀ (q : ℕ) [NeZero q], 2≤q → q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ (T d C : ℝ) (b : Bool) (e : Signs) (n : DyadicSeries.Scale) (M : Fin 3 → ℝ),
      1≤T → 0<d → (q:ℝ)/2≤C → C≤(q:ℝ)^L →
      (∀ i, 1≤M i) → (∀ i, M i≤(q:ℝ)^L) →
      T^2≤NormalizedMinusEstimate.argumentScale n C →
      NormalizedMinusEstimate.volumeScale n≤(q:ℝ)^3*T^3*(q:ℝ)^η →
      ‖∑' w, StationarySampling.term χ e C M
        (SpectralStationaryPhysical.profile χ T d C (SignedPoissonMellin.sign b) n
          (HActualMellin.realSigns e) M R P) w‖ ≤ K*T^4*(q:ℝ)^ε := by
  obtain ⟨η,D,hη,hη1,hD,hd⟩ := StationaryWideJetLoss.exists_bound hA hprime L hL hε
  obtain ⟨J,hJ,hj⟩ := SpectralStationaryPhysical.exists_leading_bound R P 13
  refine ⟨η,D*J,hη,hη1,mul_pos hD hJ,?_⟩
  intro q _ hq2 hq χ hχ T d C b e n M hT hdp hClo hCQ hM hMQ hX hV
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := zero_lt_one.trans_le hq1
  have hC : 0<C := by linarith
  have hMp : ∀ i, 0<M i := fun i => lt_of_lt_of_le (by norm_num) (hM i)
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  let F := SpectralStationaryPhysical.profile χ T d C (SignedPoissonMellin.sign b) n (HActualMellin.realSigns e) M R P
  change ‖∑' w, StationarySampling.term χ e C M F w‖ ≤ _
  by_cases ha : parameters (SignedPoissonMellin.sign b) n (HActualMellin.realSigns e) M ∈ StationaryLocalizedGeometry.centerBox
  · have hX1 : 1≤NormalizedMinusEstimate.argumentScale n C := (one_le_pow₀ hT).trans hX
    have hCH : C≤heightScale n := by
      change 1≤heightScale n/C at hX1
      simpa using (le_div_iff₀ hC).mp hX1
    have hP := StationaryWideDyadicAssembly.product_bound n (fun i => (hMp i).le) (ActualLocalizedStationaryLoss.center_upper b e n M hMp ha)
    have hHup := PrincipalSmallPhaseParameters.sqrt_volume_le hq1 hT hη.le hV
    have hs : |SignedPoissonMellin.sign b|≤1 := by cases b <;> norm_num [SignedPoissonMellin.sign]
    have hF := SpectralStationaryPhysical.contDiff_profile χ hT hdp C (SignedPoissonMellin.sign b) n (HActualMellin.realSigns e) M R P
    have hFs := SpectralStationaryPhysical.support_profile χ T d C (SignedPoissonMellin.sign b) n (HActualMellin.realSigns e) M R P
    apply (StationarySampling.norm_sum_le χ hχ e hC.ne' M hFs).trans
    exact (hd q hq2 hq χ hχ (signProduct q e) T C (heightScale n) M hT hH hClo hCQ hM hMQ hCH hP hHup
      F hF hFs J hJ.le (fun j hj13 z _ =>
        (hj χ T d C _ n _ M hT hdp hC hs ha hX j hj13 z).trans_eq (by ring))).trans_eq (by ring)
  · have hz : F = fun _ => 0 := by
      funext z
      by_contra hn
      exact ha (SpectralStationaryPhysical.center_of_profile_ne_zero χ T d C _ n _ M R P hn)
    simp only [hz,StationarySampling.term,MellinScaling.dilate,mul_zero,zero_mul,tsum_zero,norm_zero]
    positivity

end DirichletWeylBound.SpectralStationaryLoss
