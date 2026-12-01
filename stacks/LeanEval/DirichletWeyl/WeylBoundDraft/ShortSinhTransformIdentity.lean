module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhRepresentation
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshWeightedJets
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.ShortSinhTransformIdentity
open ShortPacketEnvelope ShortPacketIdentity

def sign (e : Bool) : ℝ := if e then 1 else -1
lemma sign_sq (e : Bool) : sign e^2=1 := by cases e <;> norm_num [sign]
lemma abs_sign (e : Bool) : |sign e|=1 := by cases e <;> norm_num [sign]
lemma abs_center (e : Bool) {T : ℝ} (hT : 0≤T) : |sign e*T|=T := by rw [abs_mul,abs_sign,one_mul,abs_of_nonneg hT]

def transformJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T Δ y₁ y₂ x : ℝ) : ℂ :=
  (2/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*∫ v in Ioi (0 : ℝ),
    (Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v

lemma transformJet_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    transformJet χ 0 0 T Δ y₁ y₂ x=ShortSinhSpectral.transform χ T Δ y₁ y₂ x := by
  rw [ShortSinhRepresentation.transform_eq_sinh_half χ hΔ hDT hy₁ hy₂ hx]
  unfold transformJet
  simp_rw [← ShortCoshAmplitude.amplitude_eq_jet χ hΔ hDT hy₁ hy₂]

/-- Exact original mixed-y derivative, from the existing genuine differentiation-under-integral producer. -/
lemma transformJet_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T Δ y₁ y₂ x : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    (y₁:ℂ)^l*(y₂:ℂ)^m*iteratedDeriv m (fun z₂ => iteratedDeriv l
      (fun z₁ => ShortSinhSpectral.transform χ T Δ z₁ z₂ x) y₁) y₂=
      transformJet χ l m T Δ y₁ y₂ x := by
  let w : ℝ → ℂ := fun v => (Real.cos (x*Real.sinh v) : ℂ)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hb (v : ℝ) : ‖w v‖≤1 := by simpa only [w,Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one (x*Real.sinh v)
  have he (u v : ℝ) (hu : 0<u) (hv : 0<v) : ShortSinhSpectral.transform χ T Δ u v x=
      (2/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*ShortCoshWeightedJets.weightedAmplitude χ w T Δ u v :=
    ShortSinhRepresentation.transform_eq_sinh_half χ hΔ hDT hu hv hx
  rw [CoshWeightedMixedJets.iteratedDeriv_mixed_congr he l m hy₁ hy₂,
    ShortCoshWeightedJets.normalized_mixed_deriv_const χ l m _ hw (by norm_num : (0:ℝ)≤1) hb hΔ hDT hy₁ hy₂]
  rfl

lemma integrable_cosine_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    Integrable (fun v : ℝ => (Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v) := by
  obtain ⟨C,hC,hc⟩ := ShortCoshAmplitude.exists_jet_schwartz 2 0 l m
  have hj : Continuous (ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂) :=
    continuous_iff_continuousAt.mpr (fun v => (ShortCoshAmplitude.hasDerivAt_jet_v χ 0 l m hΔ hDT hy₁ hy₂ v).continuousAt)
  apply (ShortSmallTail.integrable_kernel.const_mul C).mono'
    ((by fun_prop : Continuous (fun v : ℝ => (Real.cos (x*Real.sinh v) : ℂ))).mul hj).aestronglyMeasurable
  filter_upwards [] with v
  change ‖(Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v‖≤C*ShortSmallTail.kernel v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ 1*‖ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v‖ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
    _ ≤ C/(1+|v|)^2 := by simpa only [one_mul,pow_zero,mul_one] using hc χ T Δ y₁ y₂ v hΔ hDT hy₁ hy₂
    _ = _ := by unfold ShortSmallTail.kernel; ring

lemma transformJet_full {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    transformJet χ l m T Δ y₁ y₂ x=(1/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*
      ∫ v : ℝ, (Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v := by
  let f : ℝ → ℂ := fun v => (Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v
  have he : ∀ v, f (-v)=f v := by
    intro v
    dsimp [f]
    rw [Real.sinh_neg,mul_neg,Real.cos_neg,ShortCoshAmplitude.jet_neg]
    simp
  have h := integral_comp_neg_Ioi 0 f
  simp only [neg_zero] at h
  rw [show (fun v => f (-v))=f from funext he] at h
  have hi := integrable_cosine_jet χ l m hΔ hDT hy₁ hy₂ x
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  change (∫ v in Iic (0:ℝ), f v)+(∫ v in Ioi (0:ℝ), f v)=∫ v : ℝ, f v at ha
  rw [← h] at ha
  change (2/(Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*(∫ v in Ioi (0:ℝ),f v)=_
  rw [← ha]
  ring

def packetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T Δ y₁ y₂ x : ℝ) (s b : Bool) (v : ℝ) : ℂ :=
    (Real.cos (x*Real.sinh v) : ℂ)*centerPhase (sign s) (sign b*T) v*
      normalizedJet χ 0 l m (sign s) T Δ (sign b*T) y₁ y₂ v

lemma cosine_four_packets {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x v : ℝ) :
    (Real.cos (x*Real.sinh v) : ℂ)*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v=
      (1/2:ℂ)*∑s : Bool, ∑b : Bool, packetIntegrand χ l m T Δ y₁ y₂ x s b v := by
  rw [normalized_four_packets χ l m hΔ hDT hy₁ hy₂ v]
  simp only [Fintype.sum_bool,packetIntegrand,sign,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul]
  ring

lemma integrable_packetIntegrand {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) (s b : Bool) :
    Integrable (packetIntegrand χ l m T Δ y₁ y₂ x s b) := by
  have hDT' : Δ≤T := by nlinarith
  have hT : 0≤T := by nlinarith
  let a := normalizedJet χ 0 l m (sign s) T Δ (sign b*T) y₁ y₂
  have hi := ShortSmallPackets.integrable_normalized χ l m (sign_sq s) hΔ hDT (abs_center b hT) hy₁ hy₂
  have hc := (ShortSmallPackets.smooth_normalized χ l m (sign_sq s) hΔ hDT' (abs_center b hT).le hy₁ hy₂).continuous
  apply hi.norm.mono' (by
    have hc0 : Continuous (fun v : ℝ => (Real.cos (x*Real.sinh v) : ℂ)) := by fun_prop
    have hp : Continuous (centerPhase (sign s) (sign b*T)) := by unfold centerPhase; fun_prop
    exact ((hc0.mul hp).mul hc).aestronglyMeasurable)
  filter_upwards [] with v
  have hn : ‖centerPhase (sign s) (sign b*T) v‖=1 := by
    rw [centerPhase,Complex.norm_exp]
    simp
  rw [packetIntegrand,norm_mul,norm_mul,hn,Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

/-- Exact full-real normalization, retaining all four signs/centers. -/
theorem transformJet_four_integrals {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    transformJet χ l m T Δ y₁ y₂ x=(1/(2*Real.pi : ℂ))*(Δ : ℂ)*(T : ℂ)*
      ∑s : Bool, ∑b : Bool, ∫ v : ℝ, packetIntegrand χ l m T Δ y₁ y₂ x s b v := by
  have hDT' : Δ≤T := by nlinarith
  have hi := integrable_packetIntegrand χ l m hΔ hDT hy₁ hy₂ x
  rw [transformJet_full χ l m hΔ hDT' hy₁ hy₂ x]
  simp_rw [cosine_four_packets χ l m hΔ hDT' hy₁ hy₂ x]
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun b _ => hi s b))]
  simp_rw [integral_finsetSum _ (fun b _ => hi _ b)]
  ring

end DirichletWeylBound.ShortSinhTransformIdentity
