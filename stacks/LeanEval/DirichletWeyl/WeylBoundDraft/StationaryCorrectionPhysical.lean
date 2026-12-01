module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryCorrectionScalar
public import LeanEval.DirichletWeyl.WeylBoundDraft.TripleStationaryDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryLeadingPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.StationaryCorrectionPhysical
open RescaledFourierProfile DyadicRescale TriplePhaseStationaryDyadic

/-- Exact phase-removed Jth coefficient, including all signed quadratic derivatives. -/
def bare {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale)
    (m : Fin 3 → ℝ) (J : ℕ) : ℂ :=
  StationaryCorrectionScalar.constant J*((heightScale n*T^2*(heightScale n/c)^(-2-(J : ℝ)) : ℝ) : ℂ)*
    StationaryCorrectionAmplitude.amplitude χ T (firstScale q n) (secondScale q d n) s J (frequencyParameters s n m)

/-- The actual finite cosh expansion, with every coefficient and its common cubic phase retained. -/
lemma coshMain_eq_sum (R : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1)
    (ha : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox) :
    TripleStationaryDyadic.coshMain R χ T d c s n m hT hd hc ha=
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
        ∑ J ∈ Finset.range R, bare χ T d c s n m J := by
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂
  have hscale : (fun u => TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (scale n u))=
      fun u => CoshSpatialPhysical.prefactor T c s n*CoshSpatialUnit.unit χ T (firstScale q n) (secondScale q d n) u :=
    funext (CoshSpatialPhysical.signedAmplitude_scale χ (by linarith) hc d s n)
  unfold TripleStationaryDyadic.coshMain TripleStationaryDyadic.main
  erw [StationaryCorrectionOperator.main_eq_sum]
  rw [TriplePhaseStationaryPhysical.cubicFactor_eq hs c n m]
  simp_rw [hscale,StationaryCorrectionOperator.raw_const_mul hf]
  rw [Finset.mul_sum]
  calc
    _ = Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
        ∑ J ∈ Finset.range R,
          (NormalizedMinusEstimate.volumeScale n : ℂ)*CoshSpatialPhysical.prefactor T c s n*
          (((((2*(heightScale n/c))^(-3/2 : ℝ) : ℝ) : ℂ)*Complex.exp (-I*s*Real.pi/4)))*
          TripleStationaryOperator.coefficient (heightScale n/c) J*
          StationaryCorrectionOperator.raw s J (CoshSpatialUnit.unit χ T (firstScale q n) (secondScale q d n)) (frequencyParameters s n m) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro J hJ
      rw [← heightScale_sq n]
      unfold CoshSpatialPhysical.prefactor TripleStationaryOperator.coefficient NormalizedMinusEstimate.argumentScale
      erw [StationaryCorrectionScalar.factor J (heightScale_pos n) (div_pos (heightScale_pos n) hc)]
      rfl

lemma correction_eq_remove_phase (J : ℕ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (hT : 1≤T) (hd : 0<d) (hc : 0<c) (hs : s^2=1)
    (ha : frequencyParameters s n m∈TriplePhaseStationaryAmplitude.parameterBox) :
    bare χ T d c s n m J=
      (TripleStationaryDyadic.coshMain (J+1) χ T d c s n m hT hd hc ha-
        TripleStationaryDyadic.coshMain J χ T d c s n m hT hd hc ha)*
        Complex.exp (I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ)) := by
  rw [coshMain_eq_sum _ χ T d c s n m hT hd hc hs ha,coshMain_eq_sum _ χ T d c s n m hT hd hc hs ha,
    Finset.sum_range_succ,mul_add,add_sub_cancel_left,mul_right_comm,← Complex.exp_add]
  simp

def parameters (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => s*ε i*M i*DyadicPoisson.scales n i/heightScale n

lemma frequency_parameters (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (z : FourSpace) :
    frequencyParameters s n (StationaryLeadingPhysical.frequencies ε M z)=
      StationaryCorrectionProfile.parameters (parameters s n ε M) z := by
  funext i
  unfold frequencyParameters StationaryLeadingPhysical.frequencies StationaryCorrectionProfile.parameters parameters
  ring

/-- Literal fixed dyadic cutoff times the phase-removed actual coefficient. -/
def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
    (ε M : Fin 3 → ℝ) (J : ℕ) (z : FourSpace) : ℂ :=
  (DyadicFourierCutoff.window z : ℂ)*bare χ T d (C*z 3) s n (StationaryLeadingPhysical.frequencies ε M z) J

def prefactor (J : ℕ) (T C : ℝ) (n : DyadicSeries.Scale) : ℂ :=
  StationaryCorrectionScalar.constant J*((heightScale n*T^2*(heightScale n/C)^(-2-(J : ℝ)) : ℝ) : ℂ)

lemma profile_eq_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) {C : ℝ} (hC : 0<C)
    (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    profile χ T d C s n ε M J=fun z => prefactor J T C n*
      StationaryCorrectionProfile.unit χ T (firstScale q n) (secondScale q d n) s J (parameters s n ε M) z := by
  funext z
  by_cases hz : DyadicFourierCutoff.window z=0
  · simp [profile,StationaryCorrectionProfile.unit,StationaryCorrectionProfile.window,hz]
  · have hb := DyadicFourierCutoff.support_window hz
    have hz3 : 0<z 3 := lt_of_lt_of_le (by norm_num) (hb 3).1
    unfold profile bare
    rw [StationaryCorrectionScalar.rescale J (heightScale_pos n) hC hz3,frequency_parameters]
    unfold prefactor StationaryCorrectionProfile.unit StationaryCorrectionProfile.window
    push_cast
    ring

lemma contDiff_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d C : ℝ}
    (hT : 1≤T) (hd : 0<d) (hC : 0<C) (s : ℝ) (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    ContDiff ℝ ∞ (profile χ T d C s n ε M J) := by
  rw [profile_eq_unit χ T d hC]
  exact contDiff_const.mul (StationaryCorrectionProfile.contDiff_unit χ hT
    (CoshSpatialPhysical.firstScale_pos n) (CoshSpatialPhysical.secondScale_pos hd n) _ _ _)

lemma support_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (T d C s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (J : ℕ) :
    Function.support (profile χ T d C s n ε M J) ⊆ FourierProfileGeometry.box := by
  intro z hz
  apply DyadicFourierCutoff.support_window
  intro he
  exact hz (by simp [profile,he])

/-- Full genuine external jets of the Jth actual correction, without derivative-dependent T/X losses. -/
theorem exists_profile_bound (J N : ℕ) : ∃ K : ℝ, 0<K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d C s : ℝ) (n : DyadicSeries.Scale)
      (ε M : Fin 3 → ℝ), 1≤T → 0<d → 0<C → |s|≤1 →
      parameters s n ε M∈StationaryCorrectionProfile.centerBox →
      ∀ j≤N, ∀ z : FourSpace,
      ‖iteratedFDeriv ℝ j (profile χ T d C s n ε M J) z‖≤
        K*heightScale n*T^2*(NormalizedMinusEstimate.argumentScale n C)^(-2-(J : ℝ)) := by
  obtain ⟨B,hB,hBb⟩ := StationaryCorrectionProfile.exists_unit_bound J N
  refine ⟨(‖StationaryCorrectionScalar.constant J‖+1)*B,by positivity,?_⟩
  intro q _ χ T d C s n ε M hT hd hC hs ha j hj z
  have hH := heightScale_pos n
  have hX : 0<heightScale n/C := div_pos hH hC
  have hY₁ := CoshSpatialPhysical.firstScale_pos (q := q) n
  have hY₂ := CoshSpatialPhysical.secondScale_pos (q := q) hd n
  have hf := StationaryCorrectionProfile.contDiff_unit χ hT hY₁ hY₂ s J (parameters s n ε M)
  rw [profile_eq_unit χ T d hC]
  change ‖iteratedFDeriv ℝ j (fun z => prefactor J T C n • StationaryCorrectionProfile.unit χ T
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

/-- The complementary modulus dilation retains exactly c=q*r. -/
lemma dilate_profile {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d s : ℝ)
    (n : DyadicSeries.Scale) (ε M : Fin 3 → ℝ) (hM : ∀ i, M i≠0) {C : ℝ} (hC : C≠0) (J : ℕ) :
    MellinScaling.dilate (physicalScales q M C) (profile χ T d C s n ε M J)=fun x =>
      (DyadicFourierCutoff.window (MellinScaling.scalePoint (physicalScales q M C) x) : ℂ)*
        bare χ T d ((q : ℝ)*x 3) s n (fun i => ε i*x i.castSucc) J := by
  funext x
  have hq : (q : ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hm : StationaryLeadingPhysical.frequencies ε M (MellinScaling.scalePoint (physicalScales q M C) x)=(fun i => ε i*x i.castSucc) := by
    funext i
    simp only [StationaryLeadingPhysical.frequencies,MellinScaling.scalePoint,physicalScales,Fin.lastCases_castSucc]
    change ε i*M i*(x i.castSucc/M i)=_
    field_simp [hM i]
  have hc : C*(MellinScaling.scalePoint (physicalScales q M C) x) 3=(q : ℝ)*x 3 := by
    change C*(x 3/(C/q))=(q : ℝ)*x 3
    field_simp
  rw [MellinScaling.dilate,profile,hm,hc]

end DirichletWeylBound.StationaryCorrectionPhysical
