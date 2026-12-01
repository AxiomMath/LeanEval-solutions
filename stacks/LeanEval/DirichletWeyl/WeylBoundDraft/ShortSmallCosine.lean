module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallPackets
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortPacketIdentity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallCosine
open ShortPacketEnvelope ShortPacketIdentity ShortSmallOscillatory

lemma osc_eq (x s b v : ℝ) : osc x (s*b) v =
    Complex.exp (I*(x*Real.cosh v : ℝ))*centerPhase s b v := by
  rw [osc,centerPhase,← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cosine_carrier (x s b v : ℝ) :
    (Real.cos (x*Real.cosh v) : ℂ)*centerPhase s b v =
      (1/2 : ℂ)*(osc x (s*b) v+osc (-x) (s*b) v) := by
  rw [osc_eq,osc_eq,Complex.ofReal_cos,Complex.cos]
  have he : -((x*Real.cosh v : ℝ) : ℂ)*I=I*((-x*Real.cosh v : ℝ) : ℂ) := by push_cast; ring
  rw [he]
  have hp : ((x*Real.cosh v : ℝ) : ℂ)*I=I*((x*Real.cosh v : ℝ) : ℂ) := mul_comm _ _
  rw [hp]
  ring

lemma integrable_modulated {a : ℝ → ℂ} (ha : Continuous a) (hi : Integrable a) (x b : ℝ) :
    Integrable (fun v => a v*osc x b v) := by
  apply hi.norm.mono' (ha.mul (continuous_osc x b)).aestronglyMeasurable
  exact Eventually.of_forall (fun v => by change ‖a v*osc x b v‖≤‖a v‖; rw [norm_mul,norm_osc,mul_one])

lemma integral_cosine_carrier {a : ℝ → ℂ} (ha : Continuous a) (hi : Integrable a) (x s b : ℝ) :
    (∫ v : ℝ, (Real.cos (x*Real.cosh v) : ℂ)*centerPhase s b v*a v) =
      (1/2 : ℂ)*((∫ v : ℝ, a v*osc x (s*b) v)+(∫ v : ℝ, a v*osc (-x) (s*b) v)) := by
  rw [← integral_add (integrable_modulated ha hi x _) (integrable_modulated ha hi (-x) _),← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun v => by dsimp only; rw [cosine_carrier]; ring)

/-- Both actual cosh phases, including their exact factor one-half. -/
theorem exists_cosine_bound (n l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x R : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → 0<R → R≤1 →
    ‖∫ v : ℝ, (Real.cos (x*Real.cosh v) : ℂ)*centerPhase s b v*normalizedJet χ 0 l m s T Δ b y₁ y₂ v‖ ≤
      C*(R*((1+Δ*R+|x| *R^2)/(T*R))^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨C,hC,hc⟩ := ShortSmallPackets.exists_oscillatory_bound n l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ x R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  have hDT : Δ≤T := by nlinarith
  rw [integral_cosine_carrier (ShortSmallPackets.smooth_normalized χ l m hs hΔ hDT hb.le hy₁ hy₂).continuous
    (ShortSmallPackets.integrable_normalized χ l m hs hΔ hΔT hb hy₁ hy₂) x s b,norm_mul]
  have hpos := hc χ s T Δ b y₁ y₂ x R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  have hneg := hc χ s T Δ b y₁ y₂ (-x) R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  rw [abs_neg] at hneg
  have hhalf : ‖(1/2 : ℂ)‖=(1/2 : ℝ) := by norm_num
  rw [hhalf]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ)≤1/2)).trans
  nlinarith

end DirichletWeylBound.ShortSmallCosine
