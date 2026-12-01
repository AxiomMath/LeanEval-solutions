module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLocalizedUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryFiniteProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryLocalizedPhysical
open RescaledFourierProfile DyadicRescale TriplePhaseStationaryDyadic
open StationaryCorrectionPhysical (parameters prefactor)

/-- Genuine actual-frequency cutoff times the exact phase-removed Jth coefficient. -/
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (J : ℕ) (z : FourSpace) : ℂ :=
  (StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z) : ℂ)*
    StationaryCorrectionPhysical.profile χ T d C s n ε M J z

lemma correction_eq_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) {C : ℝ} (hC : 0<C)
    (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    correction χ T d C s n ε M J=fun z => prefactor J T C n*
      StationaryLocalizedUnit.unit χ T (firstScale q n) (secondScale q d n) s J (parameters s n ε M) z := by
  funext z
  rw [correction,StationaryCorrectionPhysical.profile_eq_unit χ T d hC,StationaryLocalizedUnit.unit_eq]
  ring

lemma contDiff_correction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    ContDiff ℝ ∞ (correction χ T d C s n ε M J) := by
  rw [correction_eq_unit χ T d hC]
  exact contDiff_const.mul (StationaryLocalizedUnit.contDiff_unit χ hT
    (CoshSpatialPhysical.firstScale_pos n) (CoshSpatialPhysical.secondScale_pos hd n) _ _ _)

lemma support_correction {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    Function.support (correction χ T d C s n ε M J) ⊆ FourierProfileGeometry.box := by
  intro z hz
  exact StationaryCorrectionPhysical.support_profile χ T d C s n ε M J (mul_ne_zero_iff.mp hz).2

/-- Full genuine external jets of the Jth actual correction, without derivative-dependent T/X losses. -/
theorem exists_correction_bound (J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (correction χ T d C s n ε M J) z‖≤
        K*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
  obtain ⟨B,hB,hBb⟩ := StationaryLocalizedUnit.exists_unit_bound J N
  refine ⟨(‖StationaryCorrectionScalar.constant J‖+1)*B,by positivity,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha j hj z
  have hH := heightScale_pos n
  have hX : 0<heightScale n/C := div_pos hH hC
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := StationaryLocalizedUnit.contDiff_unit χ hT hY₁ hY₂ s J (parameters s n ε M)
  rw [correction_eq_unit χ T d hC]
  change ‖iteratedFDeriv ℝ j (fun z => prefactor J T C n • StationaryLocalizedUnit.unit χ T
    (firstScale q n) (secondScale q d n) s J (parameters s n ε M) z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul]
  have hp : ‖prefactor J T C n‖=‖StationaryCorrectionScalar.constant J‖*(heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ))) := by
    rw [prefactor,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hp]
  calc
    _ ≤ (‖StationaryCorrectionScalar.constant J‖*(heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ))))*B :=
      mul_le_mul_of_nonneg_left (hBb χ T _ _ s hT hY₁ hY₂ hs _ ha j hj z) (by positivity)
    _ ≤ (‖StationaryCorrectionScalar.constant J‖+1)*B*heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ)) := by
      nlinarith [mul_nonneg hB.le (mul_nonneg (mul_nonneg hH.le (sq_nonneg T)) (Real.rpow_nonneg hX.le (-2-(J : ℝ))))]
    _ = _ := rfl

/-- The localized full finite expansion; no correction or transition coefficient is omitted. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (R : ℕ) (z : FourSpace) : ℂ :=
  ∑ J ∈ Finset.range R, correction χ T d C s n ε M J z

lemma profile_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (R : ℕ) (z : FourSpace) :
    profile χ T d C s n ε M R z=
      (StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z) : ℂ)*
        StationaryFiniteProfile.profile χ T d C s n ε M R z := by
  simp only [profile,correction,StationaryFiniteProfile.profile,Finset.mul_sum]

lemma contDiff_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ) :
    ContDiff ℝ ∞ (profile χ T d C s n ε M R) :=
  ContDiff.sum (fun J _ => contDiff_correction χ hT hd hC s n ε M J)

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ) :
    Function.support (profile χ T d C s n ε M R) ⊆ FourierProfileGeometry.box := by
  intro z hz
  rw [Function.mem_support,profile_eq] at hz
  exact StationaryFiniteProfile.support_profile χ T d C s n ε M R (mul_ne_zero_iff.mp hz).2

lemma center_of_profile_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ) {z : FourSpace}
    (hz : profile χ T d C s n ε M R z≠0) : parameters s n ε M∈StationaryLocalizedGeometry.centerBox := by
  have hb := support_profile χ T d C s n ε M R hz
  rw [profile_eq] at hz
  exact StationaryLocalizedGeometry.center_of_support hb (Complex.ofReal_ne_zero.mp (mul_ne_zero_iff.mp hz).1)

/-- Actual finite-sum parameter jets, retaining each X^(-2-J) factor. -/
theorem exists_profile_bound (R N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M R) z‖≤K*StationaryFiniteProfile.size R T C n := by
  choose K hK hKb using (fun J => exists_correction_bound J N)
  let B := (∑ J ∈ Finset.range R, K J)+1
  have hsum : 0≤∑ J ∈ Finset.range R, K J := Finset.sum_nonneg (fun J _ => (hK J).le)
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨B,hB,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha j hj z
  have hH := heightScale_pos n
  have hX : 0<NormalizedMinusEstimate.argumentScale n C := div_pos (heightScale_pos n) hC
  unfold profile
  rw [iteratedFDeriv_fun_sum_apply (fun J _ => (contDiff_correction χ hT hd hC s n ε M J).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ J ∈ Finset.range R, B*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
      apply Finset.sum_le_sum
      intro J hJ
      apply (hKb J χ T d C s n ε M hT hd hC hs ha j hj z).trans
      have hJB : K J≤B := (Finset.single_le_sum (fun I _ => (hK I).le) hJ).trans (by dsimp [B];linarith)
      gcongr
    _ = _ := by unfold StationaryFiniteProfile.size;simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro J hJ;ring

/-- Exact coefficient identity on the actual cutoff support, with no small-center hypothesis. -/
lemma profile_eq_remove_phase {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d C s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (R : ℕ)
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (hs : s^2=1)
    (z : FourSpace) (hz : z∈FourierProfileGeometry.box)
    (hθ : StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z)≠0) :
    ∃ (hcz : 0<C*z 3) (hm : frequencyParameters s n (StationaryLeadingPhysical.frequencies ε M z)∈TriplePhaseStationaryAmplitude.parameterBox),
      profile χ T d C s n ε M R z=
        (StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z) : ℂ)*
        (DyadicFourierCutoff.window z : ℂ)*
          TripleStationaryDyadic.coshMain R χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z) hT hd hcz hm*
          Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
            (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ)) := by
  have hcz : 0<C*z 3 := mul_pos hC (lt_of_lt_of_le (by norm_num) (hz 3).1)
  have hm : frequencyParameters s n (StationaryLeadingPhysical.frequencies ε M z)∈TriplePhaseStationaryAmplitude.parameterBox := by
    rw [StationaryCorrectionPhysical.frequency_parameters]
    exact StationaryLocalizedGeometry.theta_parameters_mem hθ
  refine ⟨hcz,hm,?_⟩
  rw [profile_eq,StationaryCorrectionPhysical.coshMain_eq_sum _ χ T d (C*z 3) s n _ hT hd hcz hs hm]
  unfold StationaryFiniteProfile.profile StationaryCorrectionPhysical.profile
  rw [← Finset.mul_sum]
  have he : Complex.exp (-I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))*
      Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies ε M z) 0*
      (StationaryLeadingPhysical.frequencies ε M z) 1*(StationaryLeadingPhysical.frequencies ε M z) 2)/(C*z 3) : ℝ) : ℂ))=1 := by rw [← Complex.exp_add];simp
  linear_combination -((StationaryFrequencyCutoff.theta (StationaryCorrectionProfile.parameters (parameters s n ε M) z) : ℂ)*
    (DyadicFourierCutoff.window z : ℂ)*∑ J ∈ Finset.range R, StationaryCorrectionPhysical.bare χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z) J)*he

lemma leading_size (T : ℝ) {C : ℝ} (hC : 0<C) (n : DyadicSeries.Scale) :
    heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)=C^2*T^2/heightScale n := by
  have hH := heightScale_pos n
  change heightScale n*T^2*(heightScale n/C)^(-2 : ℝ)=_
  rw [Real.rpow_neg (by positivity),Real.rpow_two]
  field_simp [hH.ne',hC.ne']

/-- The localized finite expansion has the full leading physical jet size on X>=1. -/
theorem exists_leading_bound (R N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryLocalizedGeometry.centerBox → 1≤NormalizedMinusEstimate.argumentScale n C →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M R) z‖≤K*C^2*T^2/heightScale n := by
  obtain ⟨K,hK,hb⟩ := exists_profile_bound R N
  refine ⟨K*((R : ℝ)+1),by positivity,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha hX j hj z
  have hH := heightScale_pos n
  calc
    _ ≤ K*StationaryFiniteProfile.size R T C n := hb χ T d C s n ε M hT hd hC hs ha j hj z
    _ ≤ K*((R : ℝ)*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (StationaryFiniteProfile.size_le hX) hK.le
    _ = K*(R : ℝ)*(C^2*T^2/heightScale n) := by
      rw [show (R : ℝ)*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)=
        (R : ℝ)*(heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ)) by ring,leading_size T hC n]
      ring
    _ ≤ (K*((R : ℝ)+1))*(C^2*T^2/heightScale n) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

/-- Actual frequency parameters after the four physical dilations, including c=q*r. -/
lemma dilate_parameters {q : ℕ} (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ)
    (hM : ∀ i, M i≠0) (C : ℝ) (x : FourSpace) :
    StationaryCorrectionProfile.parameters (parameters s n ε M) (MellinScaling.scalePoint (physicalScales q M C) x)=
      frequencyParameters s n (fun i => ε i*x i.castSucc) := by
  rw [← StationaryCorrectionPhysical.frequency_parameters]
  congr 1
  funext i
  simp only [StationaryLeadingPhysical.frequencies,MellinScaling.scalePoint,physicalScales,Fin.lastCases_castSucc]
  change ε i*M i*(x i.castSucc/M i)=_
  field_simp [hM i]

lemma dilate_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (hM : ∀ i, M i≠0) {C : ℝ} (hC : C≠0) (R : ℕ) :
    MellinScaling.dilate (physicalScales q M C) (profile χ T d C s n ε M R)=fun x =>
      (StationaryFrequencyCutoff.theta (frequencyParameters s n (fun i => ε i*x i.castSucc)) : ℂ)*
      (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) x) : ℂ)*
        ∑ J ∈ Finset.range R, StationaryCorrectionPhysical.bare χ T d ((q : ℝ)*x 3) s n (fun i => ε i*x i.castSucc) J := by
  funext x
  rw [MellinScaling.dilate,profile_eq,dilate_parameters s n ε M hM C x]
  change (StationaryFrequencyCutoff.theta (frequencyParameters s n (fun i => ε i*x i.castSucc)) : ℂ)*
    MellinScaling.dilate (physicalScales q M C) (StationaryFiniteProfile.profile χ T d C s n ε M R) x=_
  rw [StationaryFiniteProfile.dilate_profile χ T d s n ε M hM hC R]
  ring

end DirichletWeylBound.StationaryLocalizedPhysical
