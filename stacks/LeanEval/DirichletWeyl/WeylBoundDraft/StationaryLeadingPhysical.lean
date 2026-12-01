module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLeadingProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLeadingScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff
namespace DirichletWeylBound.StationaryLeadingPhysical
open CoupledPoissonWeight RescaledFourierProfile DyadicRescale TriplePhaseStationaryDyadic

/-- Only the cubic exponential is removed from the actual leading coefficient. -/
def bare {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  ((c : ℂ)^2/(2*I*(Real.pi : ℂ)))*TriplePhaseCoshAmplitude.base χ T d c n (TriplePhaseGeometry.criticalPoint m)

lemma leading_eq_bare {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    CoshSpatialConsumer.leading χ T d c n m=bare χ T d c n m*
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ)) := rfl

lemma bare_eq_remove_phase {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    bare χ T d c n m=CoshSpatialConsumer.leading χ T d c n m*
      Complex.exp (I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ)) := by
  rw [leading_eq_bare,mul_assoc,← Complex.exp_add]
  simp

def parameters (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ε i*M i*DyadicPoisson.scales n i/heightScale n

def frequencies (ε M : Fin 3 → ℝ) (z : FourSpace) : Fin 3 → ℝ := fun i => ε i*M i*z i.castSucc

/-- Exact critical-point rescaling; the four-dimensional map genuinely moves with frequency. -/
lemma critical_rescale (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (z : FourSpace) :
    scale n (StationaryParameterGeometry.critical (parameters n ε M) z)=
      TriplePhaseGeometry.criticalPoint (frequencies ε M z) := by
  have hh := heightScale_sq n
  have hh0 := (heightScale_pos n).ne'
  dsimp only [NormalizedMinusEstimate.volumeScale] at hh
  ext i
  fin_cases i <;> dsimp [scale,StationaryParameterGeometry.critical,parameters,TriplePhaseGeometry.criticalPoint,frequencies]
  all_goals field_simp
  all_goals rw [hh]
  all_goals ring

lemma base_scale {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d c : ℝ) (n : DyadicSeries.Scale) (u : Space) :
    TriplePhaseCoshAmplitude.base χ T d c n (scale n u)=
      ((T^2/heightScale n : ℝ) : ℂ)*CoshBareSpatial.unit χ T (firstScale q n) (secondScale q d n) u := by
  rw [TriplePhaseCoshAmplitude.base_eq_amplitude χ hT,normalized_cutoff_scale,
    firstVariable_scale,secondVariable_scale,CoshBareSpatial.unit_eq_amplitude]
  unfold heightScale
  push_cast
  ring

/-- The literal rescaled phase-removed leading profile, with the actual fixed four-dimensional cutoff. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (z : FourSpace) : ℂ :=
  (DyadicFourierCutoff.window z : ℂ)*bare χ T d (C*z 3) n (frequencies ε M z)

def prefactor (T C : ℝ) (n : DyadicSeries.Scale) : ℂ :=
  (1/(2*I*(Real.pi : ℂ)))*((C^2*T^2/heightScale n : ℝ) : ℂ)

lemma profile_eq_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d C : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) :
    profile χ T d C n ε M=fun z => prefactor T C n*
      StationaryLeadingProfile.unit χ T (firstScale q n) (secondScale q d n) (parameters n ε M) z := by
  funext z
  rw [profile,bare,← critical_rescale,base_scale χ hT]
  unfold prefactor StationaryLeadingProfile.unit StationaryLeadingProfile.window
  push_cast
  ring

lemma prefactor_norm (T C : ℝ) (n : DyadicSeries.Scale) :
    ‖prefactor T C n‖=(1/(2*Real.pi))*(C^2*T^2/heightScale n) :=
  StationaryLeadingScalar.norm_prefactor (heightScale_pos n) T C

lemma contDiff_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d : ℝ}
    (hT : 1≤T) (hd : 0<d) (C : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (profile χ T d C n ε M) := by
  rw [profile_eq_unit χ (by linarith)]
  exact contDiff_const.mul (StationaryLeadingProfile.contDiff_unit χ hT
    (CoshSpatialPhysical.firstScale_pos n) (CoshSpatialPhysical.secondScale_pos hd n) _)

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) :
    Function.support (profile χ T d C n ε M) ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply DyadicFourierCutoff.support_window
  intro he
  exact hz (by simp [profile,he])

/-- Genuine full external parameter jets, with exact C squared and no derivative-dependent T or X loss. -/
theorem exists_profile_bound (N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d →
      parameters n ε M ∈ StationaryParameterGeometry.parameterBox →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C n ε M) z‖≤K*C^2*T^2/heightScale n := by
  obtain ⟨K,hK,hb⟩ := StationaryLeadingProfile.exists_unit_bound N
  refine ⟨K/(2*Real.pi),by positivity,?_⟩
  intro q _ χ T d C n ε M hT hd ha j hj z
  have hH := heightScale_pos n
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := StationaryLeadingProfile.contDiff_unit χ hT hY₁ hY₂ (parameters n ε M)
  rw [profile_eq_unit χ (by linarith)]
  change ‖iteratedFDeriv ℝ j (fun z => prefactor T C n • StationaryLeadingProfile.unit χ T
    (firstScale q n) (secondScale q d n) (parameters n ε M) z) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)),norm_smul,prefactor_norm]
  calc
    _ ≤ ((1/(2*Real.pi))*(C^2*T^2/heightScale n))*K :=
      mul_le_mul_of_nonneg_left (hb χ T _ _ hT hY₁ hY₂ _ ha j hj z) (by positivity)
    _ = _ := by ring

/-- Physical comparability of each signed frequency puts the true coefficient family in its fixed box. -/
lemma parameters_mem {n : DyadicSeries.Scale} {ε M : Fin 3 → ℝ}
    (hε : ∀ i, |ε i|≤1) (hM : ∀ i, 0<M i)
    (hupper : ∀ i, M i*DyadicPoisson.scales n i≤8*heightScale n) :
    parameters n ε M ∈ StationaryParameterGeometry.parameterBox := by
  have hH := heightScale_pos n
  have ha (i : Fin 3) : |parameters n ε M i|≤8 := by
    rw [parameters,abs_div,abs_mul,abs_mul,abs_of_pos (hM i),
      abs_of_pos (DyadicPoisson.scales_pos n i),abs_of_pos hH]
    apply (div_le_iff₀ hH).mpr
    calc
      _ ≤ 1*M i*DyadicPoisson.scales n i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hε i) (hM i).le) (DyadicPoisson.scales_pos n i).le
      _ ≤ _ := by simpa using hupper i
  exact ⟨fun i => (abs_le.mp (ha i)).1,fun i => (abs_le.mp (ha i)).2⟩

/-- A central dyadic frequency box stays inside the actual stationary region on the fixed cutoff box. -/
lemma stationary_frequency_range {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (M : Fin 3 → ℝ)
    (hcenter : ∀ i, M i*DyadicPoisson.scales n i/heightScale n ∈ Icc (1/4 : ℝ) 4)
    {z : FourSpace} (hz : z ∈ FourierProfileGeometry.box) :
    frequencyParameters s n (frequencies (fun _ => s) M z) ∈ TriplePhaseStationaryAmplitude.parameterBox := by
  have hi (i : Fin 3) : frequencyParameters s n (frequencies (fun _ => s) M z) i ∈ Icc (1/8 : ℝ) 8 := by
    have he : frequencyParameters s n (frequencies (fun _ => s) M z) i=
        (M i*DyadicPoisson.scales n i/heightScale n)*z i.castSucc := by
      unfold frequencyParameters frequencies
      calc
        _ = s^2*((M i*DyadicPoisson.scales n i/heightScale n)*z i.castSucc) := by ring
        _ = _ := by rw [hs,one_mul]
    rw [he]
    constructor
    · calc
        (1/8 : ℝ) = (1/4)*(1/2) := by norm_num
        _ ≤ _ := mul_le_mul (hcenter i).1 (hz i.castSucc).1 (by norm_num) (by linarith [(hcenter i).1])
    · exact (mul_le_mul (hcenter i).2 (hz i.castSucc).2 (by linarith [(hz i.castSucc).1]) (by norm_num)).trans_eq (by norm_num)
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

/-- Equivalent physical size in terms of the original oscillation parameter X=sqrt(V)/C. -/
lemma amplitude_size {C : ℝ} (hC : 0<C) (T : ℝ) (n : DyadicSeries.Scale) :
    C^2*T^2/heightScale n=heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2 : ℝ) :=
  StationaryLeadingScalar.amplitude_size (heightScale_pos n) hC T

/-- Dilation to the genuine complementary-modulus coordinate preserves exactly c=q*r. -/
lemma dilate_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (hM : ∀ i, M i≠0) {C : ℝ} (hC : C≠0) :
    MellinScaling.dilate (physicalScales q M C) (profile χ T d C n ε M)=fun x =>
      (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) x) : ℂ)*
        bare χ T d ((q : ℝ)*x 3) n (fun i => ε i*x i.castSucc) := by
  funext x
  have hq : (q : ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hm : frequencies ε M (MellinScaling.scalePoint (physicalScales q M C) x)=(fun i => ε i*x i.castSucc) := by
    funext i
    simp only [frequencies,MellinScaling.scalePoint,physicalScales,Fin.lastCases_castSucc]
    change ε i*M i*(x i.castSucc/M i)=_
    field_simp [hM i]
  have hc : C*(MellinScaling.scalePoint (physicalScales q M C) x) 3=(q : ℝ)*x 3 := by
    change C*(x 3/(C/q))=(q : ℝ)*x 3
    field_simp
  rw [MellinScaling.dilate,profile,hm,hc]

end DirichletWeylBound.StationaryLeadingPhysical
