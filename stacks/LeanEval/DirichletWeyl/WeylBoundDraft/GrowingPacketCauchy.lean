module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketIdentity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketCauchy
open Complex Real MeasureTheory Set Filter Metric CenteredExponentialMoments
open scoped Topology

/-- Exact centered, rescaled original spectral density for sign minus. -/
def density {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b y₁ y₂ : ℝ) (z : ℂ) : ℂ :=
  (Δ:ℂ)*GrowingPacketSpectral.spectral χ j l m T Δ b y₁ y₂ 0 (I*((b:ℂ)+(Δ:ℂ)*z))

lemma scaled_height {Δ : ℝ} (hΔ : 0<Δ) {z : ℂ} (hz : |z.im|≤1/(4*Δ)) (b : ℝ) :
    |(I*((b:ℂ)+(Δ:ℂ)*z)).re|≤1/4 := by
  simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,add_im,ofReal_im,
    Complex.mul_im,Complex.ofReal_re,add_zero,zero_add,abs_neg,abs_mul,abs_of_pos hΔ]
  have h := (le_div_iff₀ (by positivity : 0<4*Δ)).mp hz
  nlinarith

lemma analyticAt_density {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (T Δ b : ℝ) (hΔ : 1≤Δ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂)
    {z : ℂ} (hz : |z.im|<1/(4*Δ)) : AnalyticAt ℂ (density χ j l m T Δ b y₁ y₂) z := by
  have hΔ0 : 0<Δ := by linarith
  have hw : |(I*((b:ℂ)+(Δ:ℂ)*z)).re|<1/4 := by
    simp only [mul_re,I_re,I_im,zero_mul,one_mul,zero_sub,add_im,ofReal_im,
      Complex.mul_im,Complex.ofReal_re,add_zero,zero_add,abs_neg,abs_mul,abs_of_pos hΔ0]
    have h := (lt_div_iff₀ (by positivity : 0<4*Δ)).mp hz
    nlinarith
  have hn : {w : ℂ | |w.re|≤1/4}∈𝓝 (I*((b:ℂ)+(Δ:ℂ)*z)) := by
    filter_upwards [((continuous_abs.comp Complex.continuous_re).continuousAt.eventually (gt_mem_nhds hw))] with w hw
    exact hw.le
  have ha := (GrowingPacketSpectral.differentiableOn_spectral χ j l m T Δ b 0 hΔ hy₁ hy₂).analyticAt hn
  have hf : AnalyticAt ℂ (fun z : ℂ => I*((b:ℂ)+(Δ:ℂ)*z)) z := by fun_prop
  exact analyticAt_const.mul (ha.comp (f:=fun z : ℂ => I*((b:ℂ)+(Δ:ℂ)*z)) (x:=z) hf)

lemma exists_density_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ : ℝ) (z : ℂ),
      1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →|z.im|≤1/(4*Δ) →
      ‖density χ j l m T Δ b y₁ y₂ z‖≤C*Δ^j*base (j+1) z.re := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketSpectral.exists_spectral_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ T Δ b y₁ y₂ z hΔ hΔT hb hy₁ hy₂ hz
  have hΔ0 : 0<Δ := by linarith
  let w := I*((b:ℂ)+(Δ:ℂ)*z)
  have h := hbound χ T Δ b y₁ y₂ 0 w.re w.im hΔ hΔT hb hy₁ hy₂ (scaled_height hΔ0 hz b)
  rw [Complex.re_add_im] at h
  have he : (w.im-b)/Δ=z.re := by dsimp [w];simp;field_simp
  simp only [mul_zero,Real.exp_zero,mul_one,he] at h
  rw [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔ0]
  exact (mul_le_mul_of_nonneg_left h hΔ0.le).trans_eq (by field_simp)

lemma radius_pos {Δ : ℝ} (hΔ : 1≤Δ) : 0<1/(8*Δ) := by positivity

lemma sphere_bounds {Δ : ℝ} (hΔ : 1≤Δ) (u : ℝ) {z : ℂ}
    (hz : z∈closedBall (u:ℂ) (1/(8*Δ))) :
    |z.im|<1/(4*Δ) ∧ |z.re-u|≤1 := by
  have hΔ0 : 0<Δ := by linarith
  rw [mem_closedBall,dist_eq_norm] at hz
  have hi := (Complex.abs_im_le_norm (z-(u:ℂ))).trans hz
  have hr := (Complex.abs_re_le_norm (z-(u:ℂ))).trans hz
  simp only [sub_im,ofReal_im,sub_zero,sub_re,ofReal_re] at hi hr
  constructor
  · apply hi.trans_lt
    apply (div_lt_div_iff₀ (by positivity : 0<8*Δ) (by positivity : 0<4*Δ)).mpr
    nlinarith
  · apply hr.trans
    exact (div_le_one (by positivity : 0<8*Δ)).mpr (by linarith)

/-- Cauchy gives explicit width losses; it does not supply a height saving. -/
lemma exists_complex_derivative_bound (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ u : ℝ),
      1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖iteratedDeriv n (density χ j l m T Δ b y₁ y₂) (u:ℂ)‖≤
        C*Δ^(j+n)*base (j+1) u := by
  obtain ⟨C,hC,hbound⟩ := exists_density_bound j l m
  refine ⟨(n.factorial:ℝ)*(C*Real.exp 1*2^(j+1))*8^n,by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ u hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0<Δ := by linarith
  have ha (z : ℂ) (hz : z∈closedBall (u:ℂ) (1/(8*Δ))) :=
    analyticAt_density χ j l m T Δ b hΔ hy₁ hy₂ (sphere_bounds hΔ u hz).1
  have hd : DiffContOnCl ℂ (density χ j l m T Δ b y₁ y₂) (ball (u:ℂ) (1/(8*Δ))) := by
    refine ⟨?_,?_⟩
    · intro z hz
      exact (ha z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
    · rw [closure_ball _ (radius_pos hΔ).ne']
      exact fun z hz => (ha z hz).continuousAt.continuousWithinAt
  have hh : ∀ z∈sphere (u:ℂ) (1/(8*Δ)), ‖density χ j l m T Δ b y₁ y₂ z‖≤
      C*Δ^j*(Real.exp 1*2^(j+1)*base (j+1) u) := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    exact (hbound χ T Δ b y₁ y₂ z hΔ hΔT hb hy₁ hy₂ (sphere_bounds hΔ u hz').1.le).trans
      (mul_le_mul_of_nonneg_left (GrowingPacketMajorant.base_close_le (j+1) (sphere_bounds hΔ u hz').2) (by positivity))
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (radius_pos hΔ) hd hh).trans_eq
  rw [div_pow,one_pow,mul_pow,pow_add]
  field_simp
  ring

lemma iteratedDeriv_restrict_real {q : ℕ} (χ : DirichletCharacter ℂ q) (n j l m : ℕ)
    (T Δ b : ℝ) (hΔ : 1≤Δ) {y₁ y₂ : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ))=
      fun u : ℝ => iteratedDeriv n (density χ j l m T Δ b y₁ y₂) (u:ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext u
    have ha := analyticAt_density χ j l m T Δ b hΔ hy₁ hy₂
      (z:=(u:ℂ)) (by simpa using (show (0:ℝ)<1/(4*Δ) by positivity))
    have hd : DifferentiableAt ℂ (iteratedDeriv n (density χ j l m T Δ b y₁ y₂)) (u:ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv n).differentiableAt
    simpa only [iteratedDeriv_succ] using hd.hasDerivAt.comp_ofReal.deriv

/-- Actual rescaled spectral derivatives are integrable with every width loss displayed. -/
theorem exists_derivative_mass (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b y₁ y₂ : ℝ),
      1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      Integrable (iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ))) ∧
      (∫ u : ℝ,‖iteratedDeriv n (fun u : ℝ => density χ j l m T Δ b y₁ y₂ (u:ℂ)) u‖)≤C*Δ^(j+n) := by
  obtain ⟨C,hC,hbound⟩ := exists_complex_derivative_bound n j l m
  let M := (∫ u : ℝ,base (j+1) u)+1
  have hM : 0<M := by
    have h0 : (0:ℝ)≤∫ u : ℝ,base (j+1) u := MeasureTheory.integral_nonneg (base_nonneg _)
    dsimp [M]
    linarith
  refine ⟨C*M,by positivity,?_⟩
  intro q χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂
  rw [iteratedDeriv_restrict_real χ n j l m T Δ b hΔ hy₁ hy₂]
  have hc : Continuous (fun u : ℝ => iteratedDeriv n (density χ j l m T Δ b y₁ y₂) (u:ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro u
    have ha := analyticAt_density χ j l m T Δ b hΔ hy₁ hy₂
      (z:=(u:ℂ)) (by simpa using (show (0:ℝ)<1/(4*Δ) by positivity))
    rw [iteratedDeriv_eq_iterate]
    exact (ha.iterated_deriv n).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hi : Integrable (fun u : ℝ => iteratedDeriv n (density χ j l m T Δ b y₁ y₂) (u:ℂ)) :=
    ((integrable_base (j+1)).const_mul (C*Δ^(j+n))).mono' hc.aestronglyMeasurable
      (Eventually.of_forall (fun u => hbound χ T Δ b y₁ y₂ u hΔ hΔT hb hy₁ hy₂))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u : ℝ,C*Δ^(j+n)*base (j+1) u :=
      integral_mono hi.norm ((integrable_base (j+1)).const_mul _) (fun u => hbound χ T Δ b y₁ y₂ u hΔ hΔT hb hy₁ hy₂)
    _ = (C*Δ^(j+n))*∫ u : ℝ,base (j+1) u := integral_const_mul _ _
    _ ≤ (C*Δ^(j+n))*M := by apply mul_le_mul_of_nonneg_left _ (by positivity);dsimp [M];linarith
    _ = _ := by ring

end DirichletWeylBound.GrowingPacketCauchy
