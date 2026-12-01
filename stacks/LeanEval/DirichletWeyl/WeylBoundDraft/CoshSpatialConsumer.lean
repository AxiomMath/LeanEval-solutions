module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpatialConsumer
open CoupledPoissonWeight TriplePhaseGeometry TriplePhaseCoshAmplitude TriplePhaseStationaryDyadic
open NormalizedMinusEstimate

/-- The actual stationary leading coefficient; the two signature phases have canceled exactly. -/
def leading {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) : ℂ :=
  ((c : ℂ)^2/(2*I*(Real.pi : ℂ)))*base χ T d c n (criticalPoint m)*
    Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))

lemma leading_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T d : ℝ) {s c : ℝ}
    (hs : s^2=1) (hc : 0<c) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m ∈ TriplePhaseStationaryAmplitude.parameterBox) :
    main s c n m (signedAmplitude χ T d c s n)=leading χ T d c n m := by
  rw [TriplePhaseStationaryPhysical.main_eq hs hc n m ha]
  by_cases hx : (NormalizedDyadicWeight.cutoff n).value (criticalPoint m)=0
  · simp [signedAmplitude,base_zero χ T d c n hx,leading]
  have hp := criticalPoint_positive hs (TriplePhaseStationaryPhysical.allowed_sign n m ha)
  have hh := height_pos hp
  have he := CoshSpatialScalar.sqrt_cancellation hc hh
  rw [signedAmplitude,argument_eq n hx]
  unfold besselArgument
  change _=leading χ T d c n m
  have hr : (2*Real.pi/(4*Real.pi*Real.sqrt ((criticalPoint m) 0*(criticalPoint m) 1*(criticalPoint m) 2)/c))=
      2*Real.pi/(4*Real.pi*height (criticalPoint m)/c) := rfl
  rw [hr]
  have hc' : (((c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m))*
      Real.sqrt (2*Real.pi/(4*Real.pi*height (criticalPoint m)/c))) : ℝ) : ℂ)=(c : ℂ)^2 := by exact_mod_cast he
  have hphase := CoshSpatialScalar.phase_cancellation s
  unfold leading
  calc
    _ = (((c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m))*
      Real.sqrt (2*Real.pi/(4*Real.pi*height (criticalPoint m)/c))) : ℝ) : ℂ)*
      (1/(2*I*(Real.pi : ℂ)))*base χ T d c n (criticalPoint m)*
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
      (Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ))*Complex.exp (-I*s*Real.pi/4)) := by push_cast;ring
    _ = _ := by rw [hc',hphase];ring

/-- The actual signed-cosh Fourier stationary estimate, with no unproved amplitude-jet premise. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      1≤T → 0<d → 0<c → s^2=1 → frequencyParameters s n m ∈ TriplePhaseStationaryAmplitude.parameterBox →
      ‖𝓕 (TriplePhaseFourier.oscillatoryMain s c (signedAmplitude χ T d c s n))
        (TriplePhaseFourier.frequency c m)-leading χ T d c n m‖≤
        C*heightScale n*T^2*(c/heightScale n)^3 := by
  obtain ⟨C,hC,hCb⟩ := TriplePhaseStationaryDyadic.exists_cosh_main_bound
  obtain ⟨D,hD,hDb⟩ := CoshSpatialPhysical.exists_signedAmplitude_bound 6
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q _ χ T d c s n m hT hd hc hs ha
  have hT0 : 0<T := by linarith
  have hH := heightScale_pos n
  have hX := CoshSpatialPhysical.argumentScale_pos hc n
  have he := hCb χ T d c s n m hT0 hd hc hs ha
    (D*T^2/(heightScale n*Real.sqrt (argumentScale n c))) (by positivity)
    (hDb χ T d c s n hT hd hc)
  rw [leading_eq χ T d hs hc n m ha] at he
  apply he.trans_eq
  have hr := CoshSpatialScalar.remainder_factor hH hX T
  change (heightScale n)^2*(T^2/(heightScale n*Real.sqrt (heightScale n/c)))*(heightScale n/c)^(-5/2 : ℝ)=
    heightScale n*T^2*(heightScale n/c)^(-3 : ℝ) at hr
  have hp : (heightScale n/c)^(-3 : ℝ)=(c/heightScale n)^3 := by
    calc
      _ = ((heightScale n/c)^(3 : ℝ))⁻¹ := Real.rpow_neg (div_pos hH hc).le _
      _ = _ := by norm_num only [Real.rpow_ofNat];rw [← inv_pow,inv_div]
  rw [hp] at hr
  calc
    _ = (C*D)*((heightScale n)^2*(T^2/(heightScale n*Real.sqrt (heightScale n/c)))*(heightScale n/c)^(-5/2 : ℝ)) := by
      rw [heightScale_sq]
      change C*volumeScale n*(D*T^2/(heightScale n*Real.sqrt (heightScale n/c)))*(heightScale n/c)^(-5/2 : ℝ)=_
      ring
    _ = _ := by rw [hr];ring

lemma leading_eq_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    leading χ T d c n m=((c : ℂ)^2/(2*I*(Real.pi : ℂ)))*
      ((NormalizedDyadicWeight.cutoff n).value (criticalPoint m) : ℂ)*(T : ℂ)^2*
      PlusCoshAmplitude.amplitude χ T (firstVariable q (criticalPoint m)) (secondVariable q d (criticalPoint m)) 0*
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ)) := by
  rw [leading,base_eq_amplitude χ hT]
  ring

end DirichletWeylBound.CoshSpatialConsumer
