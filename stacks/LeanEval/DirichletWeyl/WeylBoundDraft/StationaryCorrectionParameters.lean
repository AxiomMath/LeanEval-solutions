module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionParameters
open RescaledFourierProfile TriplePhaseStationaryDyadic

lemma common_sign_parameters {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (M : Fin 3 → ℝ) :
    StationaryCorrectionPhysical.parameters s n (fun _ => s) M=
      fun i => M i*DyadicPoisson.scales n i/heightScale n := by
  funext i
  unfold StationaryCorrectionPhysical.parameters
  rw [← pow_two,hs,one_mul]

/-- Actual higher stationary coefficients have genuine external jets of the exact claimed physical size. -/
theorem exists_actual_profile (J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
      (n : DyadicSeries.Scale) (M : Fin 3 → ℝ), ∀ (hT : 1≤T) (hd : 0<d), 0<C → s^2=1 →
      (∀ i, M i*DyadicPoisson.scales n i/heightScale n∈Icc (1/4 : ℝ) 4) →
      ∃ F : FourSpace → ℂ, ContDiff ℝ ∞ F ∧ Function.support F ⊆ FourierProfileGeometry.box ∧
        (∀ j≤N, ∀ z : FourSpace, ‖iteratedFDeriv ℝ j F z‖≤K*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ))) ∧
        ∀ z ∈ FourierProfileGeometry.box,
          ∃ (hcz : 0<C*z 3) (hm : frequencyParameters s n (StationaryLeadingPhysical.frequencies (fun _ => s) M z)∈TriplePhaseStationaryAmplitude.parameterBox),
          F z=(DyadicFourierCutoff.window z : ℂ)*
            (TripleStationaryDyadic.coshMain (J+1) χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies (fun _ => s) M z) hT hd hcz hm-
              TripleStationaryDyadic.coshMain J χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies (fun _ => s) M z) hT hd hcz hm)*
            Complex.exp (I*((2*Real.pi*((StationaryLeadingPhysical.frequencies (fun _ => s) M z) 0*
              (StationaryLeadingPhysical.frequencies (fun _ => s) M z) 1*(StationaryLeadingPhysical.frequencies (fun _ => s) M z) 2)/(C*z 3) : ℝ) : ℂ)) := by
  obtain ⟨K,hK,hKb⟩ := StationaryCorrectionPhysical.exists_profile_bound J N
  refine ⟨K,hK,?_⟩
  intro q _ χ T d C s n M hT hd hC hs hcenter
  have ha : StationaryCorrectionPhysical.parameters s n (fun _ => s) M∈StationaryCorrectionProfile.centerBox := by
    rw [common_sign_parameters hs]
    exact ⟨fun i => (hcenter i).1,fun i => (hcenter i).2⟩
  have hsabs : |s|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (s+1)],by nlinarith [sq_nonneg (s-1)]⟩
  refine ⟨StationaryCorrectionPhysical.profile χ T d C s n (fun _ => s) M J,
    StationaryCorrectionPhysical.contDiff_profile χ hT hd hC s n _ M J,
    StationaryCorrectionPhysical.support_profile χ T d C s n _ M J,
    hKb χ T d C s n _ M hT hd hC hsabs ha,?_⟩
  intro z hz
  have hcz : 0<C*z 3 := mul_pos hC (lt_of_lt_of_le (by norm_num) (hz 3).1)
  have hm := StationaryLeadingPhysical.stationary_frequency_range hs n M hcenter hz
  refine ⟨hcz,hm,?_⟩
  rw [StationaryCorrectionPhysical.profile,StationaryCorrectionPhysical.correction_eq_remove_phase J χ T d (C*z 3) s n _ hT hd hcz hs hm]
  ring

end DirichletWeylBound.StationaryCorrectionParameters
