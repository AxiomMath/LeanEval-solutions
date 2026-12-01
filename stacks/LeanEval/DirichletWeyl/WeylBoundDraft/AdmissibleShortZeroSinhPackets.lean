module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSinhCosine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortZeroSinhPackets
open AdmissibleShortPacketEnvelope AdmissibleShortPacketDerivatives AdmissibleShortPacketDecay

/-- Genuine mixed packet against either sinh phase and either center carrier. -/
theorem exists_oscillatory_bound (n l m : ℕ) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hcosh : ∀ v : ℝ, |v|≤2*R → Real.cosh v≤3/2) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → (|x|<T ∨ 4*T< |x|) →
    ‖∫ v : ℝ, normalizedJet χ 0 l m s T Δ b y₁ y₂ v*ShortSinhOscillatory.osc x (s*b) v‖ ≤
      C*((Δ/T)^n+1/Δ/(1+Δ*R)^n) := by
  choose c hc hb using fun j : ℕ => AdmissibleShortPacketDecay.exists_scaled_decay 0 j l m
  obtain ⟨D,hD,hd⟩ := GrowingPacketFiniteJets.exists_initial_segment_constant c n
  obtain ⟨E,hE,he⟩ := AdmissibleShortPacketDecay.exists_scaled_decay (n+2) 0 l m
  obtain ⟨K,hK,hk⟩ := ShortSinhOscillatory.exists_off_resonance_bound n hR hR1 hcosh
  refine ⟨K*(D+E),by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ x hs hΔ hΔT hcenter hy₁ hy₂ hcase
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
    T x (s*b) Δ (D+E) hT habs hcase hΔ (by positivity) hj ht
  exact h

open ShortPacketIdentity

/-- Both actual sinh phases, including their exact factor one-half. -/
theorem exists_cosine_bound (n l m : ℕ) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hcosh : ∀ v : ℝ, |v|≤2*R → Real.cosh v≤3/2) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → (|x|<T ∨ 4*T< |x|) →
    ‖∫ v : ℝ, (Real.cos (x*Real.sinh v) : ℂ)*centerPhase s b v*normalizedJet χ 0 l m s T Δ b y₁ y₂ v‖ ≤
      C*((Δ/T)^n+1/Δ/(1+Δ*R)^n) := by
  obtain ⟨C,hC,hc⟩ := exists_oscillatory_bound n l m hR hR1 hcosh
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ x hs hΔ hΔT hb hy₁ hy₂ hcase
  have hDT : Δ≤T := by nlinarith
  rw [ShortSinhCosine.integral_cosine_carrier (AdmissibleShortPacketDerivatives.smooth_normalized χ l m hs hΔ hDT hb.le hy₁ hy₂).continuous
    (AdmissibleShortPacketDecay.integrable_normalized χ l m hs hΔ hΔT hb hy₁ hy₂) x s b,norm_mul]
  have hpos := hc χ s T Δ b y₁ y₂ x hs hΔ hΔT hb hy₁ hy₂ hcase
  have hneg := hc χ s T Δ b y₁ y₂ (-x) hs hΔ hΔT hb hy₁ hy₂ (by simpa only [abs_neg] using hcase)
  have hhalf : ‖(1/2 : ℂ)‖=(1/2 : ℝ) := by norm_num
  rw [hhalf]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ)≤1/2)).trans
  nlinarith

end DirichletWeylBound.AdmissibleShortZeroSinhPackets
