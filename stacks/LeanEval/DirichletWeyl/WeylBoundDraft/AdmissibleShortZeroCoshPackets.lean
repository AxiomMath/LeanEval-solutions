module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCosine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortZeroCoshPackets
open AdmissibleShortPacketEnvelope AdmissibleShortPacketDerivatives AdmissibleShortPacketDecay
open ShortPacketIdentity

/-- Genuine mixed packet against either cosh phase and either center carrier. -/
theorem exists_oscillatory_bound (n l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x R : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → 0<R → R≤1 →
    ‖∫ v : ℝ, normalizedJet χ 0 l m s T Δ b y₁ y₂ v*ShortSmallOscillatory.osc x (s*b) v‖ ≤
      C*(R*((1+Δ*R+|x| *R^2)/(T*R))^n+1/Δ/(1+Δ*R)^n) := by
  choose c hc hb using fun j : ℕ => AdmissibleShortPacketDecay.exists_scaled_decay 0 j l m
  obtain ⟨D,hD,hd⟩ := GrowingPacketFiniteJets.exists_initial_segment_constant c n
  obtain ⟨E,hE,he⟩ := AdmissibleShortPacketDecay.exists_scaled_decay (n+2) 0 l m
  obtain ⟨K,hK,hk⟩ := ShortSmallOscillatory.exists_bound n
  refine ⟨K*(D+E),by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ x R hs hΔ hΔT hcenter hy₁ hy₂ hR hR1
  have hΔ0 : 0<Δ := by linarith
  have hDT : Δ≤T := by nlinarith
  have hT : 0<T := by linarith
  have habs : |s*b|=T := by
    have hsabs : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
    rw [abs_mul,hsabs,one_mul,hcenter]
  have hb0 : s*b≠0 := abs_pos.mp (by rw [habs]; exact hT)
  have hj (j : ℕ) (hj : j≤n) (v : ℝ) :
      ‖iteratedDeriv j (normalizedJet χ 0 l m s T Δ b y₁ y₂) v‖≤(D+E)*Δ^j := by
    rw [iteratedDeriv_normalized χ j l m hs hΔ hDT hcenter.le hy₁ hy₂]
    have h := hb j χ s T Δ b y₁ y₂ v hs hΔ hΔT hcenter hy₁ hy₂
    simp only [pow_zero,div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((hd j hj).trans (by linarith)) (by positivity))
  have ht (v : ℝ) : ‖normalizedJet χ 0 l m s T Δ b y₁ y₂ v‖≤(D+E)/(1+Δ*|v|)^(n+2) := by
    have h := he χ s T Δ b y₁ y₂ v hs hΔ hΔT hcenter hy₁ hy₂
    simp only [pow_zero,mul_one] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have h := hk _ (smooth_normalized χ l m hs hΔ hDT hcenter.le hy₁ hy₂)
    (integrable_normalized χ l m hs hΔ hΔT hcenter hy₁ hy₂)
    (s*b) x R Δ (D+E) hb0 hR hR1 hΔ0 (by positivity) hj ht
  simpa only [habs] using h

/-- Both actual cosh phases, including their exact factor one-half. -/
theorem exists_cosine_bound (n l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x R : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → 0<R → R≤1 →
    ‖∫ v : ℝ, (Real.cos (x*Real.cosh v) : ℂ)*centerPhase s b v*normalizedJet χ 0 l m s T Δ b y₁ y₂ v‖ ≤
      C*(R*((1+Δ*R+|x| *R^2)/(T*R))^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨C,hC,hc⟩ := exists_oscillatory_bound n l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ x R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  have hDT : Δ≤T := by nlinarith
  rw [ShortSmallCosine.integral_cosine_carrier (AdmissibleShortPacketDerivatives.smooth_normalized χ l m hs hΔ hDT hb.le hy₁ hy₂).continuous
    (AdmissibleShortPacketDecay.integrable_normalized χ l m hs hΔ hΔT hb hy₁ hy₂) x s b,norm_mul]
  have hpos := hc χ s T Δ b y₁ y₂ x R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  have hneg := hc χ s T Δ b y₁ y₂ (-x) R hs hΔ hΔT hb hy₁ hy₂ hR hR1
  rw [abs_neg] at hneg
  have hhalf : ‖(1/2 : ℂ)‖=(1/2 : ℝ) := by norm_num
  rw [hhalf]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ)≤1/2)).trans
  nlinarith

end DirichletWeylBound.AdmissibleShortZeroCoshPackets
