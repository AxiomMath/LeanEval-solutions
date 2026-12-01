module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCenteredMoments
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTest

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology
namespace DirichletWeylBound.ShortPacketDensity

/-- Actual single-center paired-sech density, including the original normalization. -/
def density (T Δ b t : ℝ) : ℝ := (Δ*T)⁻¹*t*Real.tanh (Real.pi*t)/Real.cosh ((t-b)/Δ)

def scalar (j : ℕ) (s T Δ b t : ℝ) : ℂ :=
  (2*(s : ℂ)*I*((t-b : ℝ) : ℂ))^j*(density T Δ b t : ℂ)

lemma continuous_density (T Δ b : ℝ) : Continuous (density T Δ b) := by
  have ht : Continuous (fun t : ℝ => Real.tanh (Real.pi*t)) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne')
  exact ((continuous_const.mul continuous_id).mul ht).div
    (Real.continuous_cosh.comp ((continuous_id.sub continuous_const).div_const Δ))
    (fun t => (Real.cosh_pos _).ne')

lemma continuous_scalar (j : ℕ) (s T Δ b : ℝ) : Continuous (scalar j s T Δ b) := by
  have hp : Continuous (fun t : ℝ => (2*(s : ℂ)*I*((t-b : ℝ) : ℂ))^j) := by fun_prop
  exact hp.mul (Complex.continuous_ofReal.comp (continuous_density T Δ b))

lemma density_neg (T Δ b t : ℝ) : density T Δ (-b) (-t)=density T Δ b t := by
  simp only [density,mul_neg,Real.tanh_neg,neg_mul,neg_neg]
  rw [show -t- -b=-(t-b) by ring,neg_div,Real.cosh_neg]

lemma density_add {T Δ : ℝ} (t : ℝ) :
    ((density T Δ T t+density T Δ (-T) t : ℝ) : ℂ)=
      ((Δ : ℂ)*(T : ℂ))⁻¹*(t : ℂ)*(Real.tanh (Real.pi*t) : ℂ)*SpectralTest.shortTest T Δ (t : ℂ) := by
  rw [SpectralTest.shortTest_real]
  simp only [density,sub_neg_eq_add]
  push_cast
  ring

lemma norm_density_le {T Δ : ℝ} (hT : 0 < T) (hΔ : 0 < Δ) (b t : ℝ) :
    |density T Δ b t| ≤ (2/(Δ*T))*Real.exp (-|(t-b)/Δ|)*(1+|t|) := by
  simp only [density,abs_div,abs_mul,abs_inv,
    abs_of_pos hT,abs_of_pos hΔ,abs_of_pos (Real.cosh_pos _)]
  have hc := SpectralTest.inv_cosh_le ((t-b)/Δ)
  calc
    _ = (Δ*T)⁻¹*|t| *|Real.tanh (Real.pi*t)| *(1/Real.cosh ((t-b)/Δ)) := by ring
    _ ≤ (Δ*T)⁻¹*(1+|t|)*1*(2*Real.exp (-|(t-b)/Δ|)) := by
      gcongr
      · linarith [abs_nonneg t]
      · exact (Real.abs_tanh_lt_one _).le
    _ = _ := by rw [abs_div,abs_of_pos hΔ];ring

lemma norm_scalar_le {T Δ : ℝ} (hT : 0 < T) (hΔ : 0 < Δ)
    (j : ℕ) {s : ℝ} (hs : s^2=1) (b t : ℝ) :
    ‖scalar j s T Δ b t‖ ≤ (2^(j+1)/(Δ*T))*ShortCenteredMoments.moment b Δ j t := by
  have hs' : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  rw [scalar,norm_mul,norm_pow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,hs',mul_one,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  calc
    _ ≤ (2^j*|t-b|^j)*((2/(Δ*T))*Real.exp (-|(t-b)/Δ|)*(1+|t|)) :=
      mul_le_mul_of_nonneg_left (norm_density_le hT hΔ b t) (by positivity)
    _ = _ := by unfold ShortCenteredMoments.moment;rw [pow_succ];ring

lemma exists_scalar_mass (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ s T Δ b : ℝ,
    s^2=1 → 1 ≤ Δ → Δ ≤ T → |b| ≤ T →
    Integrable (scalar j s T Δ b) ∧ (∫ t : ℝ, ‖scalar j s T Δ b t‖) ≤ C*Δ^j := by
  obtain ⟨M,hM,hMb⟩ := ShortCenteredMoments.exists_centered_moment j
  refine ⟨2^(j+1)*M,by positivity,?_⟩
  intro s T Δ b hs hΔ hΔT hb
  have hT : 0 < T := by linarith
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hi,hiB⟩ := hMb T Δ b (hΔ.trans hΔT) hΔ0 hΔT hb
  have hiS : Integrable (scalar j s T Δ b) :=
    (hi.const_mul (2^(j+1)/(Δ*T))).mono' (continuous_scalar j s T Δ b).aestronglyMeasurable
      (Eventually.of_forall (norm_scalar_le hT hΔ0 j hs b))
  refine ⟨hiS,?_⟩
  calc
    _ ≤ ∫ t : ℝ, (2^(j+1)/(Δ*T))*ShortCenteredMoments.moment b Δ j t :=
      integral_mono hiS.norm (hi.const_mul _) (norm_scalar_le hT hΔ0 j hs b)
    _ = (2^(j+1)/(Δ*T))*(∫ t : ℝ, ShortCenteredMoments.moment b Δ j t) := integral_const_mul _ _
    _ ≤ (2^(j+1)/(Δ*T))*(M*Δ^(j+1)*T) := mul_le_mul_of_nonneg_left hiB (by positivity)
    _ = _ := by rw [pow_succ];field_simp;ring

end DirichletWeylBound.ShortPacketDensity
