module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketDerivativeTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketRemote

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GrowingPacketComplete
open Complex Real MeasureTheory Set Filter ShortPacketEnvelope
open scoped Topology

lemma density_eq_rescaled {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (b u : ℝ) {T Δ y₁ y₂ : ℝ} (hT : 0<T) (hΔ : 0<Δ) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ)=
      (y₁:ℂ)^l*(y₂:ℂ)^m*ShortPacketRescale.rescaledIntegrand χ j l m (-1) T Δ b y₁ y₂ 0 u := by
  rw [GrowingPacketCauchy.density,
    show I*((b:ℂ)+(Δ:ℂ)*(u:ℂ))=((b+Δ*u:ℝ):ℂ)*I by push_cast;ring,
    GrowingPacketIdentity.spectral_real χ j l m T Δ b 0 (b+Δ*u) hy₁ hy₂,
    ShortPacketRescale.rescaledIntegrand_eq χ j l m (-1) b y₁ y₂ 0 u hT hΔ]
  ring

/-- Exact Fourier identity for the original normalized packet and the differentiated density. -/
theorem normalizedJet_eq_fourier {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (b v : ℝ) {T Δ y₁ y₂ : ℝ} (hT : 0<T) (hΔ : 0<Δ) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    normalizedJet χ j l m (-1) T Δ b y₁ y₂ v=
      ∫ u : ℝ,GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ)*
        Complex.exp (-2*I*(Δ:ℂ)*(u:ℂ)*(v:ℂ)) := by
  rw [normalizedJet,ShortPacketRescale.jet_eq_rescaled χ j l m (-1) b y₁ y₂ v hT hΔ,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [density_eq_rescaled χ j l m b u hT hΔ hy₁ hy₂]
  simp only [ShortPacketRescale.rescaledIntegrand,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  push_cast
  have he : 2*(-1:ℂ)*I*((Δ:ℂ)*(u:ℂ))*(v:ℂ)= -2*I*(Δ:ℂ)*(u:ℂ)*(v:ℂ) := by ring
  rw [he]
  ring

/-- Literal normalized rescaled density from the original packet. -/
def rescaledDensity {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ u : ℝ) : ℂ :=
  (y₁:ℂ)^l*(y₂:ℂ)^m*ShortPacketRescale.rescaledIntegrand χ j l m s T Δ b y₁ y₂ 0 u

lemma rescaledDensity_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s b u : ℝ) {T Δ y₁ y₂ : ℝ} (hT : 0<T) (hΔ : 0<Δ) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    rescaledDensity χ j l m s T Δ b y₁ y₂ u=
      (-(s:ℂ))^j*GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ) := by
  rw [density_eq_rescaled χ j l m b u hT hΔ hy₁ hy₂]
  unfold rescaledDensity ShortPacketRescale.rescaledIntegrand
  have he : 2*(s:ℂ)*I*((Δ*u:ℝ):ℂ)= (-(s:ℂ))*(2*((-1:ℝ):ℂ)*I*((Δ*u:ℝ):ℂ)) := by push_cast;ring
  rw [he,mul_pow]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  ring

lemma norm_sign (j : ℕ) {s : ℝ} (hs : s^2=1) : ‖(-(s:ℂ))^j‖=1 := by
  have ha : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  simp [ha]

/-- Both signs and both actual centers are covered by this literal-density derivative bound. -/
theorem exists_rescaled_derivative_mass (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      Integrable (iteratedDeriv n (rescaledDensity χ j l m s T Δ b y₁ y₂)) ∧
      (∫ u : ℝ,‖iteratedDeriv n (rescaledDensity χ j l m s T Δ b y₁ y₂) u‖)≤C*Δ^(j+n) := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketCauchy.exists_derivative_mass n j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂
  have he : rescaledDensity χ j l m s T Δ b y₁ y₂=
      fun u : ℝ => (-(s:ℂ))^j*GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ) :=
    funext (fun u => rescaledDensity_eq χ j l m s b u (by linarith) (by linarith) hy₁ hy₂)
  have hc : iteratedDeriv n (fun u : ℝ => (-(s:ℂ))^j*GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ))=
      fun u : ℝ => (-(s:ℂ))^j*iteratedDeriv n (fun u : ℝ => GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ)) u :=
    funext (fun u => iteratedDeriv_const_mul_field _ _)
  rw [he,hc]
  obtain ⟨hi,hbnd⟩ := hbound χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂
  refine ⟨hi.const_mul _,?_⟩
  simpa only [norm_mul,norm_sign j hs,one_mul] using hbnd

/-- Remote derivatives of the actual rescaled density have the desired width scale. -/
theorem exists_rescaled_remote_mass (n j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ : ℝ),
      s^2=1 →1≤Δ →Δ^2≤T →|b|≤T →0<y₁ →0<y₂ →
      (∫ u : ℝ,‖(GrowingPacketDerivativeTail.remote T Δ).indicator
        (iteratedDeriv n (rescaledDensity χ j l m s T Δ b y₁ y₂)) u‖)≤
          C*Δ^j*Real.exp (-T/(8*Δ)) := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketDerivativeTail.exists_sublinear_remote_mass n j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂
  have hDT : Δ≤T := by nlinarith
  have he : rescaledDensity χ j l m s T Δ b y₁ y₂=
      fun u : ℝ => (-(s:ℂ))^j*GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ) :=
    funext (fun u => rescaledDensity_eq χ j l m s b u (by linarith) (by linarith) hy₁ hy₂)
  have hc : iteratedDeriv n (fun u : ℝ => (-(s:ℂ))^j*GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ))=
      fun u : ℝ => (-(s:ℂ))^j*iteratedDeriv n (fun u : ℝ => GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ)) u :=
    funext (fun u => iteratedDeriv_const_mul_field _ _)
  rw [he,hc]
  have hn (u : ℝ) : ‖(GrowingPacketDerivativeTail.remote T Δ).indicator
      (fun u : ℝ => (-(s:ℂ))^j*iteratedDeriv n (fun u : ℝ => GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ)) u) u‖=
      ‖(GrowingPacketDerivativeTail.remote T Δ).indicator
        (iteratedDeriv n (fun u : ℝ => GrowingPacketCauchy.density χ j l m T Δ b y₁ y₂ (u:ℂ))) u‖ := by
    by_cases hu : u∈GrowingPacketDerivativeTail.remote T Δ <;> simp [hu,norm_sign j hs]
  simp_rw [hn]
  exact hbound χ T Δ b y₁ y₂ hΔ hΔT hb hy₁ hy₂

/-- Literal near/remote splitting of the original normalized packet, with its error. -/
theorem exists_near_approximation (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v-
        (∫ t : ℝ,(GrowingPacketRemote.near T b).indicator
          (GrowingPacketRemote.integrand χ j l m s T Δ b y₁ y₂ v) t)‖≤
        C*Δ^j*Real.exp (-T/(4*Δ)) := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketRemote.exists_remote_mass j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  rw [GrowingPacketRemote.split χ j l m hs hΔ hΔT hb hy₁ hy₂ v,add_sub_cancel_left]
  exact (norm_integral_le_integral_norm _).trans (hbound χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂)

/-- The genuine growing-width mixed packet bound provided by the fixed spectral strip. -/
theorem exists_mixed_exponential_bound (j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖(y₁:ℂ)^l*(y₂:ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖≤C*Δ^j*Real.exp (-|v|/2) := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketIdentity.exists_normalizedJet_exp_bound j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  rw [ShortPacketDerivatives.envelope_mixed_deriv χ j l m hs hΔ hΔT hb hy₁ hy₂]
  exact hbound χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂

/-- Scaled polynomial Fourier decay, with the width loss supplied by the fixed strip displayed. -/
theorem exists_scaled_polynomial_bound (A j l m : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^(j+A)/(1+Δ*|v|)^A := by
  obtain ⟨C,hC,hbound⟩ := GrowingPacketIdentity.exists_normalizedJet_exp_bound j l m
  obtain ⟨D,hD,hd⟩ := UnitPacketMajorant.exists_exp_power A
  refine ⟨C*D,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hv : 0<(1+Δ*|v|)^A := by positivity
  have he := hd v
  rw [Real.rpow_neg (by positivity : 0≤1+|v|),Real.rpow_natCast,← div_eq_mul_inv] at he
  have he' := (le_div_iff₀ (by positivity : 0<(1+|v|)^A)).mp he
  have hp : (1+Δ*|v|)^A≤Δ^A*(1+|v|)^A := by
    rw [← mul_pow]
    gcongr
    nlinarith [abs_nonneg v]
  apply (le_div_iff₀ hv).mpr
  calc
    _ ≤ (C*Δ^j*Real.exp (-|v|/2))*(Δ^A*(1+|v|)^A) :=
      mul_le_mul (hbound χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂) hp (by positivity) (by positivity)
    _ = (C*Δ^(j+A))*(Real.exp (-|v|/2)*(1+|v|)^A) := by rw [pow_add];ring
    _ ≤ (C*Δ^(j+A))*D := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := by ring

end DirichletWeylBound.GrowingPacketComplete
