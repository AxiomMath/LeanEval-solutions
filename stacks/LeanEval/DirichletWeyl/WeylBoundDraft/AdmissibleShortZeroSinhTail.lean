module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroUnitFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroSinhTail
open ZeroFrequencySpatialScale TriplePhaseFourier ShortSmallCutoff
open scoped FourierTransform

/-- Both genuine spatial waves, with the complete corrected amplitude. -/
def pair {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X : ℝ) (m : Fin 3→ℝ) (v : ℝ) : ℂ :=
  TriplePhaseIntegral.integral 1 (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)+
  TriplePhaseIntegral.integral (-1) (X*Real.sinh v) 1 m (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)

lemma integrable_pair {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (X : ℝ) (m : Fin 3→ℝ) :
    Integrable (pair χ T Δ Y₁ Y₂ X m) := by
  have hi (s : ℝ) : Integrable (fun v=>TriplePhaseIntegral.integral s (X*Real.sinh v) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)) := by
    simpa only [AdmissibleShortMinusSpatialOscillatory.wave_eq] using
      (AdmissibleShortMinusSpatialOscillatory.integrable_wave χ hΔ hDT hY₁ hY₂ s X m).integral_prod_right
  exact (hi 1).add (hi (-1))

def near {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ) (m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*∫v : ℝ,cutoff (v/R)*pair χ T Δ Y₁ Y₂ X m v

def tail {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R : ℝ) (m : Fin 3→ℝ) : ℂ :=
  (Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)*∫v : ℝ,(1-cutoff (v/R))*pair χ T Δ Y₁ Y₂ X m v

/-- Exact cutoff decomposition of the actual MINUS Fourier transform, with no removed contribution. -/
lemma decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ Y₁ Y₂ X : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (hX : 0<X) (R : ℝ) (m : Fin 3→ℝ) :
    𝓕 (AdmissibleShortMinusSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)=
      near χ T Δ Y₁ Y₂ X R m+tail χ T Δ Y₁ Y₂ X R m := by
  have hi := integrable_pair χ hΔ hDT hY₁ hY₂ X m
  have himul (c : ℝ→ℂ) (hc : Continuous c) (hb : ∀v,‖c v‖≤1) :
      Integrable (fun v=>c v*pair χ T Δ Y₁ Y₂ X m v) := by
    apply hi.norm.mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun v=>by
      change ‖c v*pair χ T Δ Y₁ Y₂ X m v‖≤‖pair χ T Δ Y₁ Y₂ X m v‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb v))
  have hc : Continuous (fun v : ℝ=>cutoff (v/R)) := smooth.continuous.comp (by fun_prop)
  have hp : Integrable (fun v=>cutoff (v/R)*pair χ T Δ Y₁ Y₂ X m v) := himul _ hc (fun v=>norm_le_one _)
  have hm : Integrable (fun v=>(1-cutoff (v/R))*pair χ T Δ Y₁ Y₂ X m v) :=
    himul (fun v=>1-cutoff (v/R)) (continuous_const.sub hc) (fun v=>norm_complement_le_one _)
  rw [AdmissibleShortMinusSpatialIdentity.fourier_unit χ hΔ hDT hY₁ hY₂ hX m,near,tail,←mul_add,
    ←integral_add hp hm]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v=>by dsimp only [pair];ring)

/-- Quantitative true sinh localization: the radius-R remainder saves every power of 1+XR. -/
theorem exists_tail_bound (n : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R → (∃i,m i=0) →
      ‖tail χ T Δ Y₁ Y₂ X R m‖≤(C*Δ*T/X/(1+X*R)^n)*decay m := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroHyperbolic.exists_sinh_bound (n+2)
  obtain ⟨B,hB,hb⟩ := ShortSmallTail.exists_tail_bound n
  refine ⟨B*A/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂ hX hR hm
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  let a : ℝ→ℂ := fun v=>if v=0 then 0 else pair χ T Δ Y₁ Y₂ X m v
  have ha' (v : ℝ) : ‖a v‖≤(2*A*decay m)/(1+X*|v|)^(n+2) := by
    dsimp [a]
    split_ifs with hv
    · simp only [norm_zero]
      unfold decay
      positivity
    · exact (norm_add_le _ _).trans ((add_le_add
        (ha χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX hm v hv)
        (ha χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX hm v hv)).trans_eq (by ring))
  have h := hb a (fun _=>1) X R (2*A*decay m) hX hR (by unfold decay;positivity) ha' (by intro v;norm_num)
  have he : (∫v : ℝ,(1-cutoff (v/R))*a v*(1:ℂ))=
      ∫v : ℝ,(1-cutoff (v/R))*pair χ T Δ Y₁ Y₂ X m v := by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with v hv
    simp [a,hv]
  rw [he] at h
  rw [tail,norm_mul]
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortZeroSinhTail
