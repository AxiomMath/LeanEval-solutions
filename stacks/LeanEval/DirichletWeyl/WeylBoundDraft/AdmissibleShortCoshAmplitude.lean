module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshSpectral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCoshAmplitude
open Complex MeasureTheory Set Filter AdmissibleShortCoshSpectral
open scoped Topology ContDiff

/-- Actual corrected paired-sech cosine amplitude with the original normalization. -/
def amplitude {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v : ℝ) : ℂ :=
  ((Δ:ℂ)*(T:ℂ))⁻¹*∫t : ℝ,(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
    GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂*(Real.cos (2*t*v):ℂ)

def jet {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(T Δ y₁ y₂ v : ℝ) : ℂ :=
  VerticalContour.verticalIntegral (spectral χ j l m T Δ y₁ y₂ v) 0

lemma jet_decomposition {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {T Δ y₁ y₂ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(v : ℝ) :
    jet χ j l m T Δ y₁ y₂ v=
      (ShortCoshAmplitude.jet χ j l m T Δ y₁ y₂ v-
        ShortCoshAmplitude.jet χ (j+2) l m T Δ y₁ y₂ v)/(4*(T:ℂ)^2+1) := by
  simp only [jet,ShortCoshAmplitude.jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add,spectral_decomposition]
  simp only [div_eq_mul_inv,integral_mul_const]
  rw [integral_sub
    (ShortCoshAmplitude.integrable_spectral_line χ j l m hΔ hDT hy₁ hy₂ v)
    (ShortCoshAmplitude.integrable_spectral_line χ (j+2) l m hΔ hDT hy₁ hy₂ v)]

lemma jet_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(T Δ y₁ y₂ v : ℝ) :
    jet χ j l m T Δ y₁ y₂ (-v)=(-1:ℂ)^j*jet χ j l m T Δ y₁ y₂ v := by
  simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add]
  rw [←integral_neg_eq_self (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ (-v) ((t:ℂ)*I))]
  simp only [Complex.ofReal_neg,neg_mul,spectral_neg,integral_const_mul]

lemma exists_jet_bound (j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ →
    ‖jet χ j l m T Δ y₁ y₂ v‖≤C*T^j*Real.exp (-|v|/2) := by
  obtain ⟨A,hA,ha⟩ := ShortCoshAmplitude.exists_jet_bound j l m
  obtain ⟨B,hB,hb⟩ := ShortCoshAmplitude.exists_jet_bound (j+2) l m
  refine ⟨A+B,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
  rw [jet_decomposition χ j l m hΔ hDT hy₁ hy₂ v,norm_div]
  have hd : ‖4*(T:ℂ)^2+1‖=4*T^2+1 := by
    have he : 4*(T:ℂ)^2+1=Complex.ofReal (4*T^2+1) := by push_cast;rfl
    rw [he]
    exact Complex.norm_of_nonneg (AdmissibleShortJetPowers.denominator_pos T).le
  rw [hd]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (ha χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂) (hb χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂)))
      (AdmissibleShortJetPowers.denominator_pos T).le).trans
    (AdmissibleShortJetPowers.absorb hA.le hB.le (hΔ.trans hDT) (by positivity) j)

lemma exists_jet_schwartz (A j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ →
    ‖jet χ j l m T Δ y₁ y₂ v‖≤C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound j l m
  refine ⟨C*(2^A*(A.factorial:ℝ)*Real.exp (1/2)),by positivity,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
  have hT : 0<T := zero_lt_one.trans_le (hΔ.trans hDT)
  calc
    _ ≤ C*T^j*Real.exp (-|v|/2) := hb χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
    _ ≤ C*T^j*((2^A*(A.factorial:ℝ)*Real.exp (1/2))/(1+|v|)^A) :=
      mul_le_mul_of_nonneg_left (PlusCoshAmplitude.exp_abs_schwartz A v) (by positivity)
    _ = _ := by ring

lemma hasDerivAt_jet_v {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {T Δ y₁ y₂ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(v : ℝ) :
    HasDerivAt (fun v => jet χ j l m T Δ y₁ y₂ v) (jet χ (j+1) l m T Δ y₁ y₂ v) v := by
  simp_rw [jet_decomposition χ j l m hΔ hDT hy₁ hy₂,
    jet_decomposition χ (j+1) l m hΔ hDT hy₁ hy₂]
  exact ((ShortCoshAmplitude.hasDerivAt_jet_v χ j l m hΔ hDT hy₁ hy₂ v).sub
    (ShortCoshAmplitude.hasDerivAt_jet_v χ (j+2) l m hΔ hDT hy₁ hy₂ v)).div_const (4*(T:ℂ)^2+1)

lemma amplitude_eq_jet {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(v : ℝ) :
    amplitude χ T Δ y₁ y₂ v=jet χ 0 0 0 T Δ y₁ y₂ v := by
  have hp := integrable_spectral_line χ 0 0 0 hΔ hDT hy₁ hy₂ v
  have hm := integrable_spectral_line χ 0 0 0 hΔ hDT hy₁ hy₂ (-v)
  have he : jet χ 0 0 0 T Δ y₁ y₂ v=(1/2:ℂ)*∫t : ℝ,
      spectral χ 0 0 0 T Δ y₁ y₂ v ((t:ℂ)*I)+spectral χ 0 0 0 T Δ y₁ y₂ (-v) ((t:ℂ)*I) := by
    rw [integral_add hp hm]
    have hj := jet_neg χ 0 0 0 T Δ y₁ y₂ v
    simp only [jet,VerticalContour.verticalIntegral,Complex.ofReal_zero,zero_add,pow_zero,one_mul] at hj ⊢
    rw [hj]
    ring
  rw [he,←integral_const_mul,amplitude,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [spectral_zero_real,spectral_zero_real,Complex.ofReal_cos,Complex.cos]
  push_cast
  have h₁ : -2*((t:ℂ)*I)*(v:ℂ)=((2:ℂ)*t*v)*I*(-1) := by ring
  have h₂ : -2*((t:ℂ)*I)*(-(v:ℂ))=((2:ℂ)*t*v)*I := by ring
  rw [h₁,h₂]
  simp only [mul_neg_one]
  ring_nf

lemma iteratedDeriv_jet_v {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {T Δ y₁ y₂ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂) :
    iteratedDeriv j (fun v => jet χ 0 l m T Δ y₁ y₂ v)=fun v => jet χ j l m T Δ y₁ y₂ v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext (fun v => (hasDerivAt_jet_v χ j l m hΔ hDT hy₁ hy₂ v).deriv)

lemma contDiff_amplitude {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂) : ContDiff ℝ ∞ (amplitude χ T Δ y₁ y₂) := by
  rw [show amplitude χ T Δ y₁ y₂=fun v => jet χ 0 0 0 T Δ y₁ y₂ v from funext (amplitude_eq_jet χ hΔ hDT hy₁ hy₂)]
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [iteratedDeriv_jet_v χ j 0 0 hΔ hDT hy₁ hy₂]
  exact (hasDerivAt_jet_v χ j 0 0 hΔ hDT hy₁ hy₂ v).differentiableAt

lemma exists_amplitude_schwartz (A j : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v : ℝ),1≤Δ → Δ≤T → 0<y₁ → 0<y₂ →
    ‖iteratedDeriv j (amplitude χ T Δ y₁ y₂) v‖≤C*T^j/(1+|v|)^A := by
  obtain ⟨C,hC,hb⟩ := exists_jet_schwartz A j 0 0
  refine ⟨C,hC,?_⟩
  intro q χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
  rw [show amplitude χ T Δ y₁ y₂=fun v => jet χ 0 0 0 T Δ y₁ y₂ v from funext (amplitude_eq_jet χ hΔ hDT hy₁ hy₂),
    iteratedDeriv_jet_v χ j 0 0 hΔ hDT hy₁ hy₂]
  exact hb χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂

lemma integrableOn_amplitude {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂) : IntegrableOn (amplitude χ T Δ y₁ y₂) (Ioi (0:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_bound 0 0 0
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ)<0) 0).const_mul C).mono'
    (contDiff_amplitude χ hΔ hDT hy₁ hy₂).continuous.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [amplitude_eq_jet χ hΔ hDT hy₁ hy₂]
  simpa only [pow_zero,mul_one,abs_of_pos (show 0<v from hv),show (-1/2:ℝ)*v=-v/2 by ring] using hb χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂

end DirichletWeylBound.AdmissibleShortCoshAmplitude
