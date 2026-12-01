module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortPacketRescale
open ShortPacketDensity ShortPacketEnvelope ShortPacketIdentity

/-- Exact centered coordinate density; the change of variables cancels Delta but not T. -/
def rescaledIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v u : ℝ) : ℂ :=
  (T : ℂ)⁻¹*(2*(s : ℂ)*I*((Δ*u : ℝ) : ℂ))^j*((b+Δ*u : ℝ) : ℂ)*
    (Real.tanh (Real.pi*(b+Δ*u)) : ℂ)/(Real.cosh u : ℂ)*
    iteratedDeriv l (GL2AFEWeight.weight χ 1 (b+Δ*u)) y₁*
    iteratedDeriv m (GL2AFEWeight.weight χ 2 (b+Δ*u)) y₂*
    Complex.exp (2*(s : ℂ)*I*((Δ*u : ℝ) : ℂ)*(v : ℂ))

lemma rescaledIntegrand_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s b y₁ y₂ v u : ℝ) {T Δ : ℝ} (hT : 0<T) (hΔ : 0<Δ) :
    rescaledIntegrand χ j l m s T Δ b y₁ y₂ v u=
      (Δ : ℂ)*integrand χ j l m s T Δ b y₁ y₂ v (b+Δ*u) := by
  simp only [rescaledIntegrand,integrand,scalar,density,phase,
    show b+Δ*u-b=Δ*u by ring, mul_div_cancel_left₀ u hΔ.ne']
  push_cast
  have hc : (Real.cosh u : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos u).ne'
  have hTc : (T : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hΔc : (Δ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  field_simp

lemma integral_rescale (f : ℝ → ℂ) (b : ℝ) {Δ : ℝ} (hΔ : 0<Δ) :
    (Δ : ℂ)*(∫ u : ℝ, f (b+Δ*u))=∫ t : ℝ, f t := by
  have h := Measure.integral_comp_mul_left (fun t => f (b+t)) Δ
  rw [integral_add_left_eq_self] at h
  rw [h,abs_of_pos (inv_pos.mpr hΔ)]
  simp only [Complex.real_smul,Complex.ofReal_inv]
  rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ.ne'),one_mul]

lemma jet_eq_rescaled {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s b y₁ y₂ v : ℝ) {T Δ : ℝ} (hT : 0<T) (hΔ : 0<Δ) :
    jet χ j l m s T Δ b y₁ y₂ v=∫ u : ℝ, rescaledIntegrand χ j l m s T Δ b y₁ y₂ v u := by
  simp_rw [rescaledIntegrand_eq χ j l m s b y₁ y₂ v _ hT hΔ]
  rw [integral_const_mul,integral_rescale _ b hΔ]
  rfl

/-- Genuine packet envelope integral, with residual phase exp(2*s*I*Delta*u*v). -/
theorem envelope_eq_rescaled {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s b y₁ y₂ v : ℝ) {T Δ : ℝ} (hT : 0<T) (hΔ : 0<Δ) :
    envelope χ s T Δ b y₁ y₂ v=(T : ℂ)⁻¹*∫ u : ℝ,
      ((b+Δ*u : ℝ) : ℂ)*(Real.tanh (Real.pi*(b+Δ*u)) : ℂ)/(Real.cosh u : ℂ)*
      GL2AFEWeight.weight χ 1 (b+Δ*u) y₁*GL2AFEWeight.weight χ 2 (b+Δ*u) y₂*
      Complex.exp (2*(s : ℂ)*I*((Δ*u : ℝ) : ℂ)*(v : ℂ)) := by
  rw [envelope,jet_eq_rescaled χ 0 0 0 s b y₁ y₂ v hT hΔ,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [rescaledIntegrand,pow_zero,mul_one,iteratedDeriv_zero]
  ring

end DirichletWeylBound.ShortPacketRescale
