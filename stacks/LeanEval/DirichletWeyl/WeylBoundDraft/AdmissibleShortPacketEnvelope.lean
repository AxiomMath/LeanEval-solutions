module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
namespace DirichletWeylBound.AdmissibleShortPacketEnvelope

/-- The literal corrected centered spectral density inside the genuine GL2 weight integral. -/
def integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v t : ℝ) : ℂ :=
  AdmissibleShortPacketDensity.scalar j s T Δ b t * iteratedDeriv l (GL2AFEWeight.weight χ 1 t) y₁ *
    iteratedDeriv m (GL2AFEWeight.weight χ 2 t) y₂ * ShortPacketEnvelope.phase s b v t

def jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) : ℂ := ∫ t : ℝ, integrand χ j l m s T Δ b y₁ y₂ v t

def normalizedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s T Δ b y₁ y₂ v : ℝ) : ℂ := (y₁:ℂ)^l*(y₂:ℂ)^m*jet χ j l m s T Δ b y₁ y₂ v

lemma integrand_decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s : ℝ} (hs : s^2=1) (T Δ b y₁ y₂ v t : ℝ) :
    integrand χ j l m s T Δ b y₁ y₂ v t =
      (((4*b^2+1:ℝ):ℂ)*ShortPacketEnvelope.integrand χ j l m s T Δ b y₁ y₂ v t-
        4*(b:ℂ)*(s:ℂ)*I*ShortPacketEnvelope.integrand χ (j+1) l m s T Δ b y₁ y₂ v t-
        ShortPacketEnvelope.integrand χ (j+2) l m s T Δ b y₁ y₂ v t)/(4*(T:ℂ)^2+1) := by
  unfold integrand
  rw [AdmissibleShortPacketDensity.scalar_decomposition j hs]
  unfold ShortPacketEnvelope.integrand
  ring

lemma integrable_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    Integrable (integrand χ j l m s T Δ b y₁ y₂ v) := by
  change Integrable (fun t => integrand χ j l m s T Δ b y₁ y₂ v t)
  simp_rw [integrand_decomposition χ j l m hs]
  exact (((ShortPacketEnvelope.integrable_integrand χ j l m hs hΔ hDT hb hy₁ hy₂ v).const_mul _).sub
    ((ShortPacketEnvelope.integrable_integrand χ (j+1) l m hs hΔ hDT hb hy₁ hy₂ v).const_mul _)|>.sub
      (ShortPacketEnvelope.integrable_integrand χ (j+2) l m hs hΔ hDT hb hy₁ hy₂ v)).div_const _

lemma jet_decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    jet χ j l m s T Δ b y₁ y₂ v =
      (((4*b^2+1:ℝ):ℂ)*ShortPacketEnvelope.jet χ j l m s T Δ b y₁ y₂ v-
        4*(b:ℂ)*(s:ℂ)*I*ShortPacketEnvelope.jet χ (j+1) l m s T Δ b y₁ y₂ v-
        ShortPacketEnvelope.jet χ (j+2) l m s T Δ b y₁ y₂ v)/(4*(T:ℂ)^2+1) := by
  have h₀ := (ShortPacketEnvelope.integrable_integrand χ j l m hs hΔ hDT hb hy₁ hy₂ v).const_mul (((4*b^2+1:ℝ):ℂ))
  have h₁ := (ShortPacketEnvelope.integrable_integrand χ (j+1) l m hs hΔ hDT hb hy₁ hy₂ v).const_mul (4*(b:ℂ)*(s:ℂ)*I)
  have h₂ := ShortPacketEnvelope.integrable_integrand χ (j+2) l m hs hΔ hDT hb hy₁ hy₂ v
  unfold jet
  simp_rw [integrand_decomposition χ j l m hs]
  simp_rw [div_eq_mul_inv]
  have hsub := integral_sub (h₀.sub h₁) h₂
  simp only [Pi.sub_apply] at hsub
  rw [integral_mul_const,hsub,integral_sub h₀ h₁,
    integral_const_mul,integral_const_mul]
  rfl

lemma normalized_decomposition {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) (v : ℝ) :
    normalizedJet χ j l m s T Δ b y₁ y₂ v =
      (((4*b^2+1:ℝ):ℂ)*ShortPacketEnvelope.normalizedJet χ j l m s T Δ b y₁ y₂ v-
        4*(b:ℂ)*(s:ℂ)*I*ShortPacketEnvelope.normalizedJet χ (j+1) l m s T Δ b y₁ y₂ v-
        ShortPacketEnvelope.normalizedJet χ (j+2) l m s T Δ b y₁ y₂ v)/(4*(T:ℂ)^2+1) := by
  unfold normalizedJet
  rw [jet_decomposition χ j l m hs hΔ hDT hb hy₁ hy₂]
  unfold ShortPacketEnvelope.normalizedJet
  ring

/-- Every actual corrected demodulated jet retains its Delta scale. -/
theorem exists_normalized_bound (j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ≤T →|b|≤T →0<y₁ →0<y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^j := by
  obtain ⟨A,hA,ha⟩ := ShortPacketEnvelope.exists_normalized_bound j l m
  obtain ⟨B,hB,hb⟩ := ShortPacketEnvelope.exists_normalized_bound (j+1) l m
  obtain ⟨C,hC,hc⟩ := ShortPacketEnvelope.exists_normalized_bound (j+2) l m
  refine ⟨A+B+C,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂
  rw [normalized_decomposition χ j l m hs hΔ hDT hbt hy₁ hy₂]
  exact AdmissibleShortPacketDensity.norm_combination j hs hΔ hDT hbt hA.le hB.le hC.le _ _ _
    (ha χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)
    (hb χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)
    (hc χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)

end DirichletWeylBound.AdmissibleShortPacketEnvelope
