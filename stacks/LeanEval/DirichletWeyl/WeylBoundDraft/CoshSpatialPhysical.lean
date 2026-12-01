module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.CoshSpatialPhysical
open CoupledPoissonWeight DyadicRescale NormalizedMinusEstimate
open TriplePhaseStationaryDyadic (heightScale)

/-- Exact scalar factor outside the fixed spatial profile; the original 1/(2i*pi) is retained. -/
def prefactor (T c s : ℝ) (n : DyadicSeries.Scale) : ℂ :=
  (1/(2*I*(Real.pi : ℂ)))*((T^2/(heightScale n*Real.sqrt (argumentScale n c)) : ℝ) : ℂ)*
    Complex.exp (I*((s*Real.pi/4 : ℝ) : ℂ))

lemma argumentScale_pos {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) : 0<argumentScale n c :=
  div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc

lemma firstScale_pos {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) : 0<firstScale q n :=
  div_pos (DyadicPoisson.scales_pos n 0) (by exact_mod_cast NeZero.pos q)

lemma secondScale_pos {q : ℕ} [NeZero q] {d : ℝ} (hd : 0<d) (n : DyadicSeries.Scale) : 0<secondScale q d n := by
  unfold secondScale
  exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (DyadicPoisson.scales_pos n 1))
    (DyadicPoisson.scales_pos n 2)) (pow_pos (by exact_mod_cast NeZero.pos q) 2)

lemma sqrt_factor {X z : ℝ} (_hX : 0<X) (hz : 0<z) :
    Real.sqrt (2*Real.pi/(X*z))=Real.sqrt (2*Real.pi/z)/Real.sqrt X := by
  rw [← Real.sqrt_div (div_nonneg (by positivity) hz.le)]
  congr 1
  ring

/-- Exact fixed-profile representation of the actual signed cosh amplitude at every spatial point. -/
theorem signedAmplitude_scale {q : ℕ} (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : T≠0) (hc : 0<c) (d s : ℝ) (n : DyadicSeries.Scale) (u : Space) :
    TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (scale n u)=
      prefactor T c s n*CoshSpatialUnit.unit χ T (firstScale q n) (secondScale q d n) u := by
  rw [CoshSpatialUnit.unit_eq_amplitude]
  by_cases hu : profile u=0
  · have hz : (NormalizedDyadicWeight.cutoff n).value (scale n u)=0 := by rw [normalized_cutoff_scale,hu,zero_div]
    simp [TriplePhaseCoshAmplitude.signedAmplitude,TriplePhaseCoshAmplitude.base_zero χ T d c n hz,
      CoshSpatialUnit.multiplier,hu]
  have hu' : (NormalizedDyadicWeight.cutoff n).value (scale n u)≠0 := by
    rw [normalized_cutoff_scale]
    exact div_ne_zero hu (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
  rw [TriplePhaseCoshAmplitude.signedAmplitude,TriplePhaseCoshAmplitude.argument_eq n hu',
    TriplePhaseCoshAmplitude.base_eq_amplitude χ hT,normalized_cutoff_scale,firstVariable_scale,
    secondVariable_scale,besselArgument_scale]
  have hb : 4*Real.pi*argumentScale n c*Real.sqrt (u 0*u 1*u 2)=argumentScale n c*RescaledMinusJets.bessel u := by
    simp only [RescaledMinusJets.bessel,RescaledMinusJets.coord_eq hu]
    ring
  rw [hb,sqrt_factor (argumentScale_pos hc n) (zero_lt_one.trans_le (RescaledMinusJets.bessel_lower u))]
  unfold prefactor CoshSpatialUnit.multiplier RescaledMinusJets.first RescaledMinusJets.second
  simp only [RescaledMinusJets.coord_eq hu]
  unfold TriplePhaseStationaryDyadic.heightScale
  push_cast
  ring

lemma prefactor_norm {c : ℝ} (hc : 0<c) (T s : ℝ) (n : DyadicSeries.Scale) :
    ‖prefactor T c s n‖=(1/(2*Real.pi))*(T^2/(heightScale n*Real.sqrt (argumentScale n c))) := by
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  have hX := argumentScale_pos hc n
  unfold prefactor
  rw [norm_mul,norm_mul,norm_div,norm_one,norm_mul,norm_mul,Complex.norm_ofNat,norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Complex.norm_exp]
  simp

/-- Genuine normalized spatial jets of every order, uniform in all spectral and dyadic parameters. -/
theorem exists_signedAmplitude_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale),
      1≤T → 0<d → 0<c → ∀ j≤N, ∀ u : Space,
      ‖iteratedFDeriv ℝ j (fun v => TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (scale n v)) u‖≤
        C*T^2/(heightScale n*Real.sqrt (argumentScale n c)) := by
  obtain ⟨C,hC,hb⟩ := CoshSpatialUnit.exists_unit_bound N
  refine ⟨C/(2*Real.pi),by positivity,?_⟩
  intro q _ χ T d c s n hT hd hc j hj u
  have hT0 : 0<T := by linarith
  have hY₁ := firstScale_pos (q := q) n
  have hY₂ := secondScale_pos (q := q) hd n
  have hH := TriplePhaseStationaryDyadic.heightScale_pos n
  have hX := argumentScale_pos hc n
  have he : (fun v => TriplePhaseCoshAmplitude.signedAmplitude χ T d c s n (scale n v))=
      fun v => prefactor T c s n*CoshSpatialUnit.unit χ T (firstScale q n) (secondScale q d n) v :=
    funext (signedAmplitude_scale χ hT0.ne' hc d s n)
  rw [he]
  change ‖iteratedFDeriv ℝ j (fun v => prefactor T c s n • CoshSpatialUnit.unit χ T (firstScale q n) (secondScale q d n) v) u‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((CoshSpatialUnit.contDiff_unit χ hT hY₁ hY₂).of_le (by simp)).contDiffAt,norm_smul,prefactor_norm hc]
  calc
    _ ≤ ((1/(2*Real.pi))*(T^2/(heightScale n*Real.sqrt (argumentScale n c))))*C :=
      mul_le_mul_of_nonneg_left (hb χ T _ _ hT hY₁ hY₂ j hj u) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.CoshSpatialPhysical
