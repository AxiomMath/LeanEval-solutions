module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLogMellinConsumer

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ShortMellinCoefficient
open AdmissibleShortPacketEnvelope ExponentialPhaseMellin

/-- Actual product of the scalar Mellin multiplier and the corrected demodulated packet. -/
def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (η : ℝ → ℂ)
    (P T Δ b y₁ y₂ y u v : ℝ) : ℂ :=
  ShortExponentialMultiplier.kernel η P y *
    ∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase (-b) y w:ℂ)*I)*
      normalizedJet χ 0 l m (-1) T Δ b y₁ y₂ w

lemma norm_product_le {z w : ℂ} {A B y : ℝ} (hA : 0≤A) (hy : y≠0)
    (hz : ‖z‖≤A/Real.sqrt (1+|y|)) (hw : ‖w‖≤B/Real.sqrt |y|) :
    ‖z*w‖≤A*B/|y| := by
  have hy0 : 0 < |y| := abs_pos.mpr hy
  have hs : 0 < Real.sqrt |y| := Real.sqrt_pos.mpr hy0
  have hz' : ‖z‖≤A/Real.sqrt |y| := hz.trans
    (div_le_div_of_nonneg_left hA hs (Real.sqrt_le_sqrt (by linarith)))
  calc
    ‖z*w‖ = ‖z‖*‖w‖ := norm_mul _ _
    _ ≤ (A/Real.sqrt |y|)*(B/Real.sqrt |y|) :=
      mul_le_mul hz' hw (norm_nonneg _) (by positivity)
    _ = A*B/|y| := by rw [div_mul_div_comm,← pow_two,Real.sq_sqrt (abs_nonneg y)]

/-- Two genuine stationary square-root estimates give the anisotropic R/abs(y) gain. -/
theorem exists_bound (l m : ℕ) {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
    Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ B : ℝ, 0≤B →
      (∀ j≤5, ∀ z∈Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) z‖≤B) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (P T Δ b y₁ y₂ y R u v : ℝ),
      1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →y≠0 →0<R →R≤1 →u<v →
      (∀ w∈uIcc u v, w≠0 ∧ |w|≤R) →
      ‖coefficient χ l m η P T Δ b y₁ y₂ y u v‖ ≤ C*B*R/|y| := by
  obtain ⟨C₁,hC₁,h₁⟩ := ShortExponentialMultiplier.exists_sqrt_bound hu
  obtain ⟨C₂,hC₂,h₂⟩ := AdmissibleShortLogMellinConsumer.exists_bound l m
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro η hη hs B hB hjet q χ P T Δ b y₁ y₂ y R u v hΔ hDT hb hy₁ hy₂ hy hR hR1 huv hw
  have h := norm_product_le (by positivity : 0≤C₁*B) hy
    (h₁ η hη hs P y B hB hjet)
    (h₂ χ T Δ b y₁ y₂ y R u v hΔ hDT hb hy₁ hy₂ hy hR hR1 huv hw)
  simpa only [coefficient] using h.trans_eq (by ring)

/-- Explicit stationary scale algebra, keeping both localization constants. -/
lemma stationary_scale {T X R y A c : ℝ} (hT : 0<T) (hX : 0<X)
    (hA : 0≤A) (hc : 0<c) (hR : R≤A*T/X) (hy : c*T^2/X≤|y|) :
    R/|y|≤(A/c)/T := by
  have hlower : 0<c*T^2/X := by positivity
  calc
    R/|y| ≤ (A*T/X)/|y| := div_le_div_of_nonneg_right hR (abs_nonneg y)
    _ ≤ (A*T/X)/(c*T^2/X) := div_le_div_of_nonneg_left (by positivity) hlower hy
    _ = (A/c)/T := by field_simp

/-- A literal 1/T coefficient estimate once the actual stationary v/y ranges are established. -/
theorem exists_stationary_bound (l m : ℕ) {u₀ u₁ : ℝ} (hu : u₀<u₁) : ∃ C : ℝ, 0<C ∧
    ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
    Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
    ∀ B : ℝ, 0≤B →
      (∀ j≤5, ∀ z∈Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) z‖≤B) →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (P T Δ b y₁ y₂ y R u v X A c : ℝ),
      1≤Δ →Δ^2≤T →|b|=T →0<y₁ →0<y₂ →0<R →R≤1 →u<v →
      (∀ w∈uIcc u v, w≠0 ∧ |w|≤R) →
      0<X →0≤A →0<c →R≤A*T/X →c*T^2/X≤|y| →
      ‖coefficient χ l m η P T Δ b y₁ y₂ y u v‖ ≤ (C*B*(A/c))/T := by
  obtain ⟨C,hC,hbound⟩ := exists_bound l m hu
  refine ⟨C,hC,?_⟩
  intro η hη hs B hB hjet q χ P T Δ b y₁ y₂ y R u v X A c hΔ hDT hb hy₁ hy₂ hR hR1 huv hw hX hA hc hRadius hFreq
  have hT : 0<T := by nlinarith
  have hy0 : 0 < |y| := (show 0<c*T^2/X by positivity).trans_le hFreq
  have h := hbound η hη hs B hB hjet χ P T Δ b y₁ y₂ y R u v hΔ hDT hb hy₁ hy₂
    (abs_pos.mp hy0) hR hR1 huv hw
  calc
    _ ≤ C*B*R/|y| := h
    _ = C*B*(R/|y|) := by ring
    _ ≤ C*B*((A/c)/T) := mul_le_mul_of_nonneg_left
      (stationary_scale hT hX hA hc hRadius hFreq) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.ShortMellinCoefficient
