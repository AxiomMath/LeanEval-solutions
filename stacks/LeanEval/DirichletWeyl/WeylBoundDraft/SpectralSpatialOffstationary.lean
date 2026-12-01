module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryExpansion
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFrequencyPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryLattice

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.SpectralSpatialOffstationary
open TriplePhaseGeometry TriplePhaseStationaryDyadic NormalizedMinusEstimate
open ActualCoshOffstationary (Offstationary frequencyScale frequencies)
open SpectralStationaryExpansion (signedFourier)

theorem exists_bound (R N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      1≤T → 0<d → 0<c → s^2=1 → T^2≤argumentScale n c → Offstationary s n m →
      ‖signedFourier R χ T d c s n m‖ ≤
        C*heightScale n*T^2/Real.sqrt (argumentScale n c)*(c/frequencyScale n m)^N := by
  obtain ⟨C,hC,hCb⟩ := OffstationaryIntegral.exists_bound N
  obtain ⟨D,hD,hDb⟩ := CoshSpectralFinitePhysical.exists_signedAmplitude_bound R N
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hTX hoff
  have hsabs : |s|≤1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hH := heightScale_pos n
  have hV := volumeScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have ha := CoshSpectralFinitePhysical.contDiff_signedAmplitude R χ hT hd c s n
  have hscale : ContDiff ℝ ∞ (DyadicRescale.scale n) := by
    have he : DyadicRescale.scale n=(DyadicFourierRescale.scaleMap n : Vector → Vector) :=
      (funext (DyadicFourierRescale.scaleMap_apply n)).symm
    rw [he]
    exact (DyadicFourierRescale.scaleMap n).contDiff
  have he := hCb s (heightScale n) c (frequencies n m) hs hH hc.ne' hoff
    (fun u => CoshSpectralFinitePhysical.signedAmplitude R χ T d c s n (DyadicRescale.scale n u)) (ha.comp hscale)
    (TriplePhaseFourier.support_scaled n (CoshSpectralFiniteFourier.signedAmplitude_support R χ T d c s n))
    (D*T^2/(heightScale n*Real.sqrt (argumentScale n c))) (by positivity)
    (hDb χ T d c s n hT hd hc hsabs hTX)
  unfold signedFourier
  rw [TriplePhaseFourier.fourier_eq_integral,TriplePhaseFourier.integral_scale s c m n,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV]
  change volumeScale n*‖TriplePhaseIntegral.integral s (heightScale n) c (frequencies n m)
    (fun u => CoshSpectralFinitePhysical.signedAmplitude R χ T d c s n (DyadicRescale.scale n u))‖≤_
  apply (mul_le_mul_of_nonneg_left he hV.le).trans_eq
  rw [← heightScale_sq,abs_of_pos hc]
  unfold frequencyScale
  field_simp

/-- The genuine smooth complement has arbitrary spatial oscillation decay for the full spectral main. -/
theorem exists_complement_bound (R P : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ)
      (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), 1≤T → 0<d → 0<c → s^2=1 → T^2≤argumentScale n c →
      ‖(1-(StationaryFrequencyPartition.weight s n m : ℂ))*signedFourier R χ T d c s n m‖≤
        C*heightScale n*T^2*(argumentScale n c)^(-2-(P : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_bound R (P+2)
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hTX
  have hH := heightScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have hX1 : 1≤argumentScale n c := (one_le_pow₀ hT).trans hTX
  have hF : 0<frequencyScale n m := hH.trans_le (OffstationaryLattice.height_le_frequencyScale n m)
  have hroot : 1≤Real.sqrt (argumentScale n c) := (Real.le_sqrt (by norm_num) hX.le).mpr (by simpa using hX1)
  by_cases hθ : StationaryFrequencyPartition.weight s n m=1
  · rw [hθ,Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    positivity
  have hoff := StationaryFrequencyPartition.offstationary_of_weight_ne_one hs n m hθ
  rw [norm_mul]
  have hp : (c/heightScale n)^(P+2)=(argumentScale n c)^(-2-(P : ℝ)) := by
    rw [show (-2-(P : ℝ))=-((P+2 : ℕ) : ℝ) by push_cast;ring,Real.rpow_neg hX.le,Real.rpow_natCast,← inv_pow]
    change (c/heightScale n)^(P+2)=(heightScale n/c)⁻¹^(P+2)
    rw [inv_div]
  calc
    _ ≤ 1*‖signedFourier R χ T d c s n m‖ :=
      mul_le_mul_of_nonneg_right (StationaryFrequencyPartition.norm_complement_le_one s n m) (norm_nonneg _)
    _ ≤ C*heightScale n*T^2/Real.sqrt (argumentScale n c)*(c/frequencyScale n m)^(P+2) := by
      simpa only [one_mul] using hb χ T d c s n m hT hd hc hs hTX hoff
    _ ≤ (C*heightScale n*T^2)*(c/heightScale n)^(P+2) := by
      apply mul_le_mul (div_le_self (by positivity) hroot) _ (by positivity) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left hc.le hH (OffstationaryLattice.height_le_frequencyScale n m)
    _ = _ := by rw [hp]

end DirichletWeylBound.SpectralSpatialOffstationary
