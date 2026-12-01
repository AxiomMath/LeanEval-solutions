module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseHessian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseStationaryPhysical
open ProductMellin TriplePhaseGeometry TriplePhaseStationaryAmplitude TriplePhaseStationaryDyadic

lemma criticalPoint_scale {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    DyadicRescale.scale n (criticalPoint (frequencyParameters s n m))=criticalPoint m := by
  have he := heightScale_sq n
  unfold NormalizedMinusEstimate.volumeScale at he
  apply PiLp.ext
  intro i
  fin_cases i <;> dsimp [DyadicRescale.scale,criticalPoint,frequencyParameters]
  all_goals field_simp [(heightScale_pos n).ne']
  all_goals rw [hs,he]; ring

lemma frequency_product {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    s*heightScale n*(frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2)=
      m 0*m 1*m 2 := by
  have he := heightScale_sq n
  unfold NormalizedMinusEstimate.volumeScale at he
  unfold frequencyParameters
  field_simp [(heightScale_pos n).ne']
  calc
    _ = s^2*s^2*(m 0*m 1*m 2)*(DyadicPoisson.scales n 0*DyadicPoisson.scales n 1*DyadicPoisson.scales n 2) := by ring
    _ = _ := by rw [hs,← he];ring

lemma allowed_sign {s : ℝ} (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m ∈ parameterBox) : ∀ i, 0<s*m i := by
  intro i
  have hi := TriplePhaseStationaryIntegral.parameter_positive ha i
  unfold frequencyParameters at hi
  exact (mul_pos_iff_of_pos_right (DyadicPoisson.scales_pos n i)).mp
    ((div_pos_iff_of_pos_right (heightScale_pos n)).mp hi)

/-- The fixed normalized parameter box is exactly the allowed-sign dyadic frequency region. -/
lemma parameterBox_iff {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    frequencyParameters s n m ∈ parameterBox ↔
      (∀ i, 0<s*m i) ∧ (∀ i, heightScale n/8≤|m i| *DyadicPoisson.scales n i ∧
        |m i| *DyadicPoisson.scales n i≤8*heightScale n) := by
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have habs (hm : ∀ i, 0<s*m i) (i : Fin 3) : |m i|=s*m i := by
    simpa [abs_mul,hsabs] using (abs_of_pos (hm i))
  constructor
  · intro ha
    have hm := allowed_sign n m ha
    refine ⟨hm,fun i => ?_⟩
    have hi := And.intro (ha.1 i) (ha.2 i)
    change 1/8≤s*m i*DyadicPoisson.scales n i/heightScale n ∧
      s*m i*DyadicPoisson.scales n i/heightScale n≤8 at hi
    rw [habs hm i]
    constructor
    · have h := (le_div_iff₀ (heightScale_pos n)).mp hi.1
      linarith
    · exact (div_le_iff₀ (heightScale_pos n)).mp hi.2
  · rintro ⟨hm,hb⟩
    have h (i : Fin 3) : 1/8≤frequencyParameters s n m i ∧ frequencyParameters s n m i≤8 := by
      change 1/8≤s*m i*DyadicPoisson.scales n i/heightScale n ∧
        s*m i*DyadicPoisson.scales n i/heightScale n≤8
      have hi := hb i
      rw [habs hm i] at hi
      exact ⟨(le_div_iff₀ (heightScale_pos n)).mpr (by linarith [hi.1]),
        (div_le_iff₀ (heightScale_pos n)).mpr hi.2⟩
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩

lemma cubicFactor_eq {s : ℝ} (hs : s^2=1) (c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    TriplePhaseStationaryIntegral.cubicFactor s (heightScale n/c) (frequencyParameters s n m)=
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ)) := by
  unfold TriplePhaseStationaryIntegral.cubicFactor
  have he := frequency_product hs n m
  have hr : -2*Real.pi*(heightScale n/c)*s*(frequencyParameters s n m 0*
      frequencyParameters s n m 1*frequencyParameters s n m 2)= -2*Real.pi*(m 0*m 1*m 2)/c := by
    calc
      _ = (-2*Real.pi/c)*(s*heightScale n*(frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2)) := by ring
      _ = _ := by rw [he];ring
  rw [hr]
  congr 1
  push_cast
  ring

lemma physical_height {s : ℝ} (hs : s^2=1) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m ∈ parameterBox) :
    height (criticalPoint m)=heightScale n*(frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2) := by
  rw [height_criticalPoint hs (allowed_sign n m ha),← frequency_product hs n m]
  linear_combination (heightScale n*(frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2))*hs

lemma main_coefficient {s c : ℝ} (hs : s^2=1) (hc : 0<c) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m ∈ parameterBox) :
    NormalizedMinusEstimate.volumeScale n*(heightScale n/c)^(-3/2 : ℝ)*
      Real.sqrt (2*(frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2))=
      c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m)) := by
  let P := frequencyParameters s n m 0*frequencyParameters s n m 1*frequencyParameters s n m 2
  have hpow : (heightScale n)^2*(heightScale n)^(-3/2 : ℝ)=Real.sqrt (heightScale n) := by
    rw [← Real.rpow_natCast,← Real.rpow_add (heightScale_pos n),Real.sqrt_eq_rpow]
    norm_num
  change NormalizedMinusEstimate.volumeScale n*(heightScale n/c)^(-3/2 : ℝ)*Real.sqrt (2*P)=_
  calc
    _ = c^(3/2 : ℝ)*((heightScale n)^2*(heightScale n)^(-3/2 : ℝ))*Real.sqrt (2*P) := by
      rw [Real.div_rpow (heightScale_pos n).le hc.le,show (-3/2 : ℝ)= -(3/2) by ring,Real.rpow_neg hc.le,div_inv_eq_mul,← heightScale_sq n]
      ring
    _ = c^(3/2 : ℝ)*Real.sqrt (heightScale n*(2*P)) := by
      rw [hpow,mul_assoc,← Real.sqrt_mul (heightScale_pos n).le]
    _ = _ := by
      rw [physical_height hs n m ha]
      congr 2
      dsimp [P]
      ring

/-- Physical leading term: genuine critical point, correct cubic Fourier phase and Hessian magnitude. -/
lemma main_eq {s c : ℝ} (hs : s^2=1) (hc : 0<c) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ)
    (ha : frequencyParameters s n m ∈ parameterBox) (f : Vector → ℂ) :
    main s c n m f=
      ((c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m)) : ℝ) : ℂ)*
      Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
      Complex.exp (-I*s*Real.pi/4)*f (criticalPoint m) := by
  rw [main,TriplePhaseStationaryIntegral.main_eq ha (div_pos (heightScale_pos n) hc),
    cubicFactor_eq hs,criticalPoint_scale hs]
  have he := main_coefficient hs hc n m ha
  rw [← he]
  push_cast
  ring

lemma determinant_magnitude {s : ℝ} (hs : s^2=1) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0<s*m i) :
    |Matrix.det (TriplePhaseHessian.hessian s (criticalPoint m))|^(-1/2 : ℝ)=
      Real.sqrt (2*height (criticalPoint m)) := by
  have hh := height_pos (criticalPoint_positive hs hm)
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  rw [TriplePhaseHessian.determinant hs (criticalPoint_positive hs hm),abs_div,hsabs,
    abs_of_pos (mul_pos (by norm_num) hh),one_div,Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]
  norm_num

lemma remainder_power (n : DyadicSeries.Scale) {c : ℝ} (hc : 0<c) :
    (heightScale n/c)^(-5/2 : ℝ)=(c/heightScale n)^(5/2 : ℝ) := by
  rw [show (-5/2 : ℝ)= -(5/2) by ring,Real.rpow_neg (div_pos (heightScale_pos n) hc).le,← Real.inv_rpow (div_pos (heightScale_pos n) hc).le,inv_div]

/-- The physical stationary expansion with the exact first-order coefficient and a true six-jet remainder. -/
theorem exists_stationary_bound : ∃ C : ℝ, 0<C ∧
    ∀ (s c : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ), s^2=1 → 0<c →
      frequencyParameters s n m ∈ parameterBox →
      ∀ f : Vector → ℂ, ContDiff ℝ ∞ f →
        Function.support f ⊆ box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i) →
      ∀ B : ℝ, 0≤B →
        (∀ j≤6, ∀ u : Vector, ‖iteratedFDeriv ℝ j (fun v => f (DyadicRescale.scale n v)) u‖≤B) →
        ‖TriplePhaseIntegral.integral s 1 c m f-
          ((c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m)) : ℝ) : ℂ)*
          Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
          Complex.exp (-I*s*Real.pi/4)*f (criticalPoint m)‖≤
          C*NormalizedMinusEstimate.volumeScale n*B*(c/heightScale n)^(5/2 : ℝ) := by
  obtain ⟨C,hC,hCb⟩ := TriplePhaseStationaryDyadic.exists_stationary_bound
  refine ⟨C,hC,?_⟩
  intro s c n m hs hc hm f hf hfbox B hB hb
  have he := hCb s c n m hs hc hm f hf hfbox B hB hb
  rwa [main_eq hs hc n m hm f,remainder_power n hc] at he

/-- The literal signed cosh Fourier main has the physical cubic stationary leading term. -/
theorem exists_cosh_main_bound : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ),
      0<T → 0<d → 0<c → s^2=1 → frequencyParameters s n m ∈ parameterBox →
      ∀ B : ℝ, 0≤B →
        (∀ j≤6, ∀ u : Vector, ‖iteratedFDeriv ℝ j
          (fun v => TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (DyadicRescale.scale n v)) u‖≤B) →
      ‖𝓕 (TriplePhaseFourier.oscillatoryMain s c (TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n))
        (TriplePhaseFourier.frequency c m)-
        ((c^(3/2 : ℝ)*Real.sqrt (2*height (criticalPoint m)) : ℝ) : ℂ)*
          Complex.exp (-I*((2*Real.pi*(m 0*m 1*m 2)/c : ℝ) : ℂ))*
          Complex.exp (-I*s*Real.pi/4)*TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (criticalPoint m)‖≤
        C*NormalizedMinusEstimate.volumeScale n*B*(c/heightScale n)^(5/2 : ℝ) := by
  obtain ⟨C,hC,hCb⟩ := TriplePhaseStationaryDyadic.exists_cosh_main_bound
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hs hm B hB hb
  have he := hCb χ T d c s n m hT hd hc hs hm B hB hb
  rwa [main_eq hs hc n m hm _,remainder_power n hc] at he

end DirichletWeylBound.TriplePhaseStationaryPhysical
