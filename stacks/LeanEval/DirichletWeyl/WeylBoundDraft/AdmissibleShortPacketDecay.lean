module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPacketDerivatives
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketHeightDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortPacketDecay
open AdmissibleShortPacketEnvelope AdmissibleShortPacketDerivatives

/-- The actual corrected demodulated packets retain arbitrary decay on the Delta-scaled spectral line. -/
theorem exists_scaled_decay (N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 →1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v‖≤C*Δ^j/(1+Δ*|v|)^N := by
  obtain ⟨A,hA,ha⟩ := GrowingPacketHeightDecay.exists_scaled_decay N j l m
  obtain ⟨B,hB,hb⟩ := GrowingPacketHeightDecay.exists_scaled_decay N (j+1) l m
  obtain ⟨C,hC,hc⟩ := GrowingPacketHeightDecay.exists_scaled_decay N (j+2) l m
  refine ⟨A+B+C,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂
  have hDT' : Δ≤T := by nlinarith
  have hD : 0 < (1+Δ*|v|)^N := by positivity
  rw [normalized_decomposition χ j l m hs hΔ hDT' hbt.le hy₁ hy₂]
  have h := AdmissibleShortPacketDensity.norm_combination j hs hΔ hDT' hbt.le
    (div_nonneg hA.le hD.le) (div_nonneg hB.le hD.le) (div_nonneg hC.le hD.le) _ _ _
    (by simpa only [div_mul_eq_mul_div] using ha χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)
    (by simpa only [div_mul_eq_mul_div] using hb χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)
    (by simpa only [div_mul_eq_mul_div] using hc χ s T Δ b y₁ y₂ v hs hΔ hDT hbt hy₁ hy₂)
  exact h.trans_eq (by ring)

lemma deriv_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    deriv (normalizedJet χ 0 l m s T Δ b y₁ y₂)=normalizedJet χ 1 l m s T Δ b y₁ y₂ := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_normalized χ 1 l m hs hΔ hDT hb hy₁ hy₂

lemma integrable_normalized {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {s T Δ b y₁ y₂ : ℝ} (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hb : |b|=T)
    (hy₁ : 0<y₁) (hy₂ : 0<y₂) : Integrable (normalizedJet χ 0 l m s T Δ b y₁ y₂) := by
  obtain ⟨C,hC,hc⟩ := exists_scaled_decay 2 0 l m
  have hΔ0 : 0<Δ := by linarith
  have hDT' : Δ≤T := by nlinarith
  apply ((ShortSmallTail.integrable_scaled_kernel hΔ0).const_mul C).mono'
    (smooth_normalized χ l m hs hΔ hDT' hb.le hy₁ hy₂).continuous.aestronglyMeasurable
  exact Eventually.of_forall (fun v => by simpa only [pow_zero,mul_one,div_eq_mul_inv,one_mul] using hc χ s T Δ b y₁ y₂ v hs hΔ hDT hb hy₁ hy₂)

/-- True uniform total variation of the corrected demodulated packet. -/
theorem exists_variation_bound (l m : ℕ) : ∃ V : ℝ, 0<V ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ : ℝ),
      s^2=1 →1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →
      (∀ v : ℝ, ‖normalizedJet χ 0 l m s T Δ b y₁ y₂ v‖≤V) ∧
      Integrable (deriv (normalizedJet χ 0 l m s T Δ b y₁ y₂)) ∧
      (∫ v : ℝ, ‖deriv (normalizedJet χ 0 l m s T Δ b y₁ y₂) v‖)≤V := by
  obtain ⟨A,hA,ha⟩ := exists_scaled_decay 0 0 l m
  obtain ⟨D,hD,hd⟩ := exists_scaled_decay 2 1 l m
  let K := ∫ v : ℝ, ShortSmallTail.kernel v
  have hK : 0≤K := integral_nonneg ShortSmallTail.kernel_nonneg
  refine ⟨A+D*K,by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ hs hΔ hDT hb hy₁ hy₂
  have hΔ0 : 0<Δ := by linarith
  have hDT' : Δ≤T := by nlinarith
  have hsmooth := smooth_normalized χ l m hs hΔ hDT' hb.le hy₁ hy₂
  have hmajor := (ShortSmallTail.integrable_scaled_kernel hΔ0).const_mul (D*Δ)
  have hbound (v : ℝ) : ‖deriv (normalizedJet χ 0 l m s T Δ b y₁ y₂) v‖≤D*Δ*(1/(1+Δ*|v|)^2) := by
    rw [deriv_normalized χ l m hs hΔ hDT' hb.le hy₁ hy₂]
    simpa only [pow_one,div_eq_mul_inv,one_mul] using hd χ s T Δ b y₁ y₂ v hs hΔ hDT hb hy₁ hy₂
  have hi : Integrable (deriv (normalizedJet χ 0 l m s T Δ b y₁ y₂)) :=
    hmajor.mono' (hsmooth.continuous_deriv (by simp)).aestronglyMeasurable (Eventually.of_forall hbound)
  refine ⟨?_,hi,?_⟩
  · intro v
    have h := ha χ s T Δ b y₁ y₂ v hs hΔ hDT hb hy₁ hy₂
    simp only [pow_zero,mul_one,div_one] at h
    exact h.trans (le_add_of_nonneg_right (mul_nonneg hD.le hK))
  · calc
      _ ≤ ∫ v : ℝ, D*Δ*(1/(1+Δ*|v|)^2) := integral_mono hi.norm hmajor hbound
      _ = D*K := by rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel hΔ0]; dsimp [K]; field_simp
      _ ≤ _ := le_add_of_nonneg_left hA.le

end DirichletWeylBound.AdmissibleShortPacketDecay
