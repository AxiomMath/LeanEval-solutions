module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketHeightDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallOscillatory
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.ShortSmallPackets
open ShortPacketEnvelope ShortPacketDerivatives

lemma iteratedDeriv_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv j (normalizedJet χ 0 l m s T Δ b y₁ y₂)=normalizedJet χ j l m s T Δ b y₁ y₂ := by
  funext v
  change iteratedDeriv j (fun v => (y₁:ℂ)^l*(y₂:ℂ)^m*jet χ 0 l m s T Δ b y₁ y₂ v) v =
    (y₁:ℂ)^l*(y₂:ℂ)^m*jet χ j l m s T Δ b y₁ y₂ v
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_jet_v χ j l m hs hΔ hΔT hb hy₁ hy₂]

lemma smooth_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) : ContDiff ℝ ∞ (normalizedJet χ 0 l m s T Δ b y₁ y₂) := by
  have hjet : ContDiff ℝ ∞ (jet χ 0 l m s T Δ b y₁ y₂) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _ v
    rw [iteratedDeriv_jet_v χ j l m hs hΔ hΔT hb hy₁ hy₂]
    exact (hasDerivAt_jet_v χ j l m hs hΔ hΔT hb hy₁ hy₂ v).differentiableAt
  exact contDiff_const.mul hjet

lemma integrable_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hΔT : Δ^2≤T) (hb : |b|=T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) : Integrable (normalizedJet χ 0 l m s T Δ b y₁ y₂) := by
  obtain ⟨C,hC,hc⟩ := GrowingPacketHeightDecay.exists_scaled_decay 2 0 l m
  have hΔ0 : 0<Δ := by linarith
  have hDT : Δ≤T := by nlinarith
  apply ((ShortSmallTail.integrable_scaled_kernel hΔ0).const_mul C).mono'
    (smooth_normalized χ l m hs hΔ hDT hb.le hy₁ hy₂).continuous.aestronglyMeasurable
  exact Eventually.of_forall (fun v => by simpa only [pow_zero,mul_one,div_eq_mul_inv,one_mul] using hc χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂)

/-- Genuine mixed packet against either cosh phase and either center carrier. -/
theorem exists_oscillatory_bound (n l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ x R : ℝ),
    s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<y₁ → 0<y₂ → 0<R → R≤1 →
    ‖∫ v : ℝ, normalizedJet χ 0 l m s T Δ b y₁ y₂ v*ShortSmallOscillatory.osc x (s*b) v‖ ≤
      C*(R*((1+Δ*R+|x| *R^2)/(T*R))^n+1/Δ/(1+Δ*R)^n) := by
  choose c hc hb using fun j : ℕ => GrowingPacketHeightDecay.exists_scaled_decay 0 j l m
  obtain ⟨D,hD,hd⟩ := GrowingPacketFiniteJets.exists_initial_segment_constant c n
  obtain ⟨E,hE,he⟩ := GrowingPacketHeightDecay.exists_scaled_decay (n+2) 0 l m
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

end DirichletWeylBound.ShortSmallPackets
