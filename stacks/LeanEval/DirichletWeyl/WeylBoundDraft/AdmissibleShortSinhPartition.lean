module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhResidualPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortMinusSpatialUnit
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryComplementGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhPartition
open Complex Real MeasureTheory Set Filter CoupledPoissonWeight
open TriplePhaseFourier
open scoped FourierTransform

/-- The original sinh spatial integral at each real v, including v=0. -/
def original {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

def nearCutoff (X R v : ℝ) : ℂ := ShortSmallCutoff.cutoff (X*v/R)

def theta (s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  (StationaryFrequencyCutoff.theta (StationaryComplementGeometry.parameters s (X*Real.sinh v) m):ℂ)

def near {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  nearCutoff X R v*original χ T Δ Y₁ Y₂ s X m v

def retained {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  ((1-nearCutoff X R v)*theta s X m v)*original χ T Δ Y₁ Y₂ s X m v

/-- Literal original complement, retained as a separate summand before any projection. -/
def remainder {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ℂ :=
  original χ T Δ Y₁ Y₂ s X m v-near χ T Δ Y₁ Y₂ s X R m v-retained χ T Δ Y₁ Y₂ s X R m v

lemma remainder_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ)(v : ℝ) :
    remainder χ T Δ Y₁ Y₂ s X R m v=
      ((1-nearCutoff X R v)*(1-theta s X m v))*original χ T Δ Y₁ Y₂ s X m v := by
  unfold remainder near retained
  ring

lemma nearCutoff_one {X R v : ℝ}(hX : 0<X)(hR : 0<R)(hv : |v|≤R/X) : nearCutoff X R v=1 := by
  apply ShortSmallCutoff.one
  rw [abs_div,abs_mul,abs_of_pos hX,abs_of_pos hR]
  apply (div_le_one hR).mpr
  have h := (le_div_iff₀ hX).mp hv
  nlinarith

lemma nearCutoff_zero {X R v : ℝ}(hX : 0<X)(hR : 0<R)(hv : 2*R/X < |v|) : nearCutoff X R v=0 := by
  by_contra hn
  have hb := abs_le.mpr (ShortSmallCutoff.support_subset hn)
  rw [abs_div,abs_mul,abs_of_pos hX,abs_of_pos hR] at hb
  have h := (div_le_iff₀ hR).mp hb
  have hv' := (div_lt_iff₀ hX).mp hv
  nlinarith

lemma measurable_theta (s X : ℝ)(m : Fin 3→ℝ) : Measurable (theta s X m) := by
  apply Complex.measurable_ofReal.comp
  apply StationaryFrequencyCutoff.contDiff_theta.continuous.measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.div (measurable_const.mul Real.continuous_sinh.measurable)

lemma norm_theta (s X : ℝ)(m : Fin 3→ℝ)(v : ℝ) : ‖theta s X m v‖≤1 := by
  rw [theta,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (StationaryFrequencyCutoff.theta_nonneg _)]
  exact StationaryFrequencyCutoff.theta_le_one _

lemma integrable_original {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(s X : ℝ)(m : Fin 3→ℝ) :
    Integrable (original χ T Δ Y₁ Y₂ s X m) := by
  unfold original
  simpa only [AdmissibleShortMinusSpatialOscillatory.wave_eq] using
    (AdmissibleShortMinusSpatialOscillatory.integrable_wave χ hΔ hDT hY₁ hY₂ s X m).integral_prod_right

lemma continuous_nearCutoff (X R : ℝ) : Continuous (nearCutoff X R) :=
  ShortSmallCutoff.smooth.continuous.comp (by fun_prop)

lemma integrable_near {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(s X R : ℝ)(m : Fin 3→ℝ) :
    Integrable (near χ T Δ Y₁ Y₂ s X R m) :=
  (integrable_original χ hΔ hDT hY₁ hY₂ s X m).bdd_mul
    (continuous_nearCutoff X R).aestronglyMeasurable
    (Eventually.of_forall (fun v=>ShortSmallCutoff.norm_le_one (X*v/R)))

lemma integrable_retained {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(s X R : ℝ)(m : Fin 3→ℝ) :
    Integrable (retained χ T Δ Y₁ Y₂ s X R m) := by
  apply (integrable_original χ hΔ hDT hY₁ hY₂ s X m).bdd_mul
    (((measurable_const.sub (continuous_nearCutoff X R).measurable).mul (measurable_theta s X m)).aestronglyMeasurable)
  filter_upwards [] with v
  change ‖(1-nearCutoff X R v)*theta s X m v‖≤1
  rw [norm_mul]
  exact (mul_le_mul (ShortSmallCutoff.norm_complement_le_one _) (norm_theta s X m v)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

lemma integrable_remainder {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(s X R : ℝ)(m : Fin 3→ℝ) :
    Integrable (remainder χ T Δ Y₁ Y₂ s X R m) :=
  ((integrable_original χ hΔ hDT hY₁ hY₂ s X m).sub
    (integrable_near χ hΔ hDT hY₁ hY₂ s X R m)).sub
      (integrable_retained χ hΔ hDT hY₁ hY₂ s X R m)

def unitNear {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*∫v : ℝ,
    near χ T Δ Y₁ Y₂ 1 X R m v+near χ T Δ Y₁ Y₂ (-1) X R m v

def unitRetained {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*∫v : ℝ,
    retained χ T Δ Y₁ Y₂ 1 X R m v+retained χ T Δ Y₁ Y₂ (-1) X R m v

def unitRemainder {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*∫v : ℝ,
    remainder χ T Δ Y₁ Y₂ 1 X R m v+remainder χ T Δ Y₁ Y₂ (-1) X R m v

/-- Exact MINUS transform identity; the genuine v=0 contribution remains the first summand. -/
theorem unit_decomposition {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(R : ℝ)(m : Fin 3→ℝ) :
    𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)=
      unitNear χ T Δ Y₁ Y₂ X R m+unitRetained χ T Δ Y₁ Y₂ X R m+unitRemainder χ T Δ Y₁ Y₂ X R m := by
  have hn := integrable_near χ hΔ hDT hY₁ hY₂
  have ht := integrable_retained χ hΔ hDT hY₁ hY₂
  have hr := integrable_remainder χ hΔ hDT hY₁ hY₂
  have hnt := integral_add ((hn 1 X R m).add (hn (-1) X R m)) ((ht 1 X R m).add (ht (-1) X R m))
  have hall := integral_add (((hn 1 X R m).add (hn (-1) X R m)).add
    ((ht 1 X R m).add (ht (-1) X R m))) ((hr 1 X R m).add (hr (-1) X R m))
  simp only [Pi.add_apply] at hnt hall
  rw [AdmissibleShortMinusSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,
    unitNear,unitRetained,unitRemainder,←mul_add,←mul_add,←hnt,←hall]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  simp only [remainder,original]
  ring

/-- Every original frequency has genuine nearzero mass O(Delta*T*R/X). -/
theorem exists_near_bound : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R →
      ‖unitNear χ T Δ Y₁ Y₂ X R m‖≤C*Δ*T*R/X := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortMinusSpatialUnit.exists_trivial_spatial_bound
  let K : ℝ := (∫v : ℝ,‖ShortSmallCutoff.cutoff v‖)+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨A*K/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX hR
  have hc : Integrable (fun v : ℝ=>‖ShortSmallCutoff.cutoff v‖) :=
    (ShortSmallCutoff.smooth.continuous.integrable_of_hasCompactSupport ShortSmallCutoff.compact).norm
  have hi : Integrable (fun v : ℝ=>‖nearCutoff X R v‖) := by
    simpa only [nearCutoff,mul_div_assoc,div_mul_eq_mul_div] using hc.comp_mul_left' (div_pos hX hR).ne'
  have hb (v : ℝ) : ‖near χ T Δ Y₁ Y₂ 1 X R m v+near χ T Δ Y₁ Y₂ (-1) X R m v‖≤
      (2*A)*‖nearCutoff X R v‖ := by
    apply (norm_add_le _ _).trans
    simp only [near,norm_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (ha χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ v) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ha χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ v) (norm_nonneg _))).trans_eq (by ring)
  have hh := norm_integral_le_of_norm_le (hi.const_mul (2*A)) (Eventually.of_forall hb)
  rw [integral_const_mul] at hh
  have he : (∫v : ℝ,‖nearCutoff X R v‖)=(R/X)*(∫v : ℝ,‖ShortSmallCutoff.cutoff v‖) := by
    simp only [nearCutoff,show ∀v : ℝ,X*v/R=(X/R)*v from fun v=>by ring]
    have h := Measure.integral_comp_mul_left (fun v : ℝ=>‖ShortSmallCutoff.cutoff v‖) (X/R)
    simpa only [abs_of_pos (inv_pos.mpr (div_pos hX hR)),smul_eq_mul,inv_div,abs_of_pos (div_pos hR hX)] using h
  rw [he] at hh
  have hmass : (∫v : ℝ,‖ShortSmallCutoff.cutoff v‖)≤K := by dsimp [K];linarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (div_pos hR hX).le) (by positivity))
  rw [unitNear,norm_mul]
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have he : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [he]
  exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortSinhPartition
