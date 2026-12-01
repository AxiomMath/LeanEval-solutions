module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralStationaryUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLocalizedPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.SpectralStationaryPhysical
open RescaledFourierProfile DyadicRescale TriplePhaseStationaryDyadic
open StationaryCorrectionPhysical (parameters prefactor)

/-- Exact normalized two-order correction. The literal stationary identity is proved separately. -/
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (R J : ℕ) (z : FourSpace) : ℂ :=
  prefactor J T C n*SpectralStationaryUnit.unit χ T (firstScale q n) (secondScale q d n) s
    (NormalizedMinusEstimate.argumentScale n C) R J (parameters s n ε M) z

theorem contDiff_correction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 1≤T) (hd : 0<d) (C s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R J : ℕ) :
    ContDiff ℝ ∞ (correction χ T d C s n ε M R J) :=
  contDiff_const.mul (SpectralStationaryUnit.contDiff_unit χ hT
    (CoshSpatialPhysical.firstScale_pos n) (CoshSpatialPhysical.secondScale_pos hd n) _ _ _ _ _)

theorem support_correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R J : ℕ) :
    Function.support (correction χ T d C s n ε M R J) ⊆ FourierProfileGeometry.box := by
  intro z hz
  exact SpectralStationaryUnit.support_unit χ T _ _ s _ R J _ (right_ne_zero_of_mul hz)

theorem exists_correction_bound (R J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox → T^2≤NormalizedMinusEstimate.argumentScale n C →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (correction χ T d C s n ε M R J) z‖≤
        K*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
  obtain ⟨B,hB,hBb⟩ := SpectralStationaryUnit.exists_unit_bound R J N
  refine ⟨(‖StationaryCorrectionScalar.constant J‖+1)*B,by positivity,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha hTX j hj z
  have hH := heightScale_pos n
  have hX : 0<heightScale n/C := div_pos hH hC
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := SpectralStationaryUnit.contDiff_unit χ hT hY₁ hY₂ s (NormalizedMinusEstimate.argumentScale n C) R J (parameters s n ε M)
  unfold correction
  change ‖iteratedFDeriv ℝ j (fun z => prefactor J T C n • SpectralStationaryUnit.unit χ T
    (firstScale q n) (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n C) R J (parameters s n ε M) z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul]
  have hp : ‖prefactor J T C n‖=‖StationaryCorrectionScalar.constant J‖*(heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ))) := by
    rw [prefactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hp]
  calc
    _ ≤ (‖StationaryCorrectionScalar.constant J‖*(heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ))))*B :=
      mul_le_mul_of_nonneg_left (hBb χ T _ _ s (NormalizedMinusEstimate.argumentScale n C) hT hY₁ hY₂ hs hTX _ ha j hj z) (by positivity)
    _ ≤ (‖StationaryCorrectionScalar.constant J‖+1)*B*heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ)) := by
      nlinarith [mul_nonneg hB.le (mul_nonneg (mul_nonneg hH.le (sq_nonneg T)) (Real.rpow_nonneg hX.le (-2-(J : ℝ))))]
    _ = _ := rfl

/-- Every spectral coefficient and every selected spatial correction is present. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (R P : ℕ) (z : FourSpace) : ℂ :=
  ∑ J∈Finset.range P, correction χ T d C s n ε M R J z

theorem contDiff_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 1≤T) (hd : 0<d) (C s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R P : ℕ) :
    ContDiff ℝ ∞ (profile χ T d C s n ε M R P) :=
  ContDiff.sum (fun J _ => contDiff_correction χ hT hd C s n ε M R J)

theorem support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R P : ℕ) :
    Function.support (profile χ T d C s n ε M R P) ⊆ FourierProfileGeometry.box := by
  intro z hz
  by_contra hh
  exact hz (Finset.sum_eq_zero (fun J _ => not_not.mp (fun hn => hh (support_correction χ T d C s n ε M R J hn))))

theorem center_of_profile_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R P : ℕ) {z : FourSpace}
    (hz : profile χ T d C s n ε M R P z≠0) : parameters s n ε M∈StationaryLocalizedGeometry.centerBox := by
  have hb := support_profile χ T d C s n ε M R P hz
  obtain ⟨J,_hJ,hJ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hu := right_ne_zero_of_mul hJ
  obtain ⟨k,_hk,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hθ : StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z)≠0 := by
    intro he
    exact hk (by simp [SpectralStationaryUnit.correction,StationaryLocalizedUnit.window,he])
  exact StationaryLocalizedGeometry.center_of_support hb hθ

theorem exists_profile_bound (R P N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox → T^2≤NormalizedMinusEstimate.argumentScale n C →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M R P) z‖≤K*StationaryFiniteProfile.size P T C n := by
  choose K hK hKb using (fun J => exists_correction_bound R J N)
  let B := (∑ J ∈ Finset.range P, K J)+1
  have hsum : 0≤∑ J ∈ Finset.range P, K J := Finset.sum_nonneg (fun J _ => (hK J).le)
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨B,hB,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha hTX j hj z
  have hH := heightScale_pos n
  have hX : 0<NormalizedMinusEstimate.argumentScale n C := div_pos (heightScale_pos n) hC
  unfold profile
  rw [iteratedFDeriv_fun_sum_apply (fun J _ => (contDiff_correction χ hT hd C s n ε M R J).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ J ∈ Finset.range P, B*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
      apply Finset.sum_le_sum
      intro J hJ
      apply (hKb J χ T d C s n ε M hT hd hC hs ha hTX j hj z).trans
      have hJB : K J≤B := (Finset.single_le_sum (fun I _ => (hK I).le) hJ).trans (by dsimp [B];linarith)
      gcongr
    _ = _ := by unfold StationaryFiniteProfile.size;simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro J hJ;ring

theorem exists_leading_bound (R P N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox → T^2≤NormalizedMinusEstimate.argumentScale n C →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M R P) z‖≤K*C^2*T^2/heightScale n := by
  obtain ⟨K,hK,hb⟩ := exists_profile_bound R P N
  refine ⟨K*((P : ℝ)+1),by positivity,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha hX j hj z
  have hH := heightScale_pos n
  have hX1 : 1≤NormalizedMinusEstimate.argumentScale n C := (one_le_pow₀ hT).trans hX
  calc
    _ ≤ K*StationaryFiniteProfile.size P T C n := hb χ T d C s n ε M hT hd hC hs ha hX j hj z
    _ ≤ K*((P : ℝ)*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (StationaryFiniteProfile.size_le hX1) hK.le
    _ = K*(P : ℝ)*(C^2*T^2/heightScale n) := by
      rw [show (P : ℝ)*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)=
        (P : ℝ)*(heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)) by ring,StationaryLocalizedPhysical.leading_size T hC n]
      ring
    _ ≤ (K*((P : ℝ)+1))*(C^2*T^2/heightScale n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.SpectralStationaryPhysical
