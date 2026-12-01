module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianPhysical
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSpectralFixedCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianCutoff
open AdmissibleShortGaussianPhysical

/-- Genuine fixed physical cutoff times the actual moving Gaussian packet. -/
def clipped {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ) (v : ℝ) : ℂ :=
  (ShortSpectralFixedCutoff.cutoff v:ℂ)*physical χ j l m σ s T Δ b Y₁ Y₂ X a v

lemma support_clipped {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ) :
    Function.support (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) ⊆ Icc (-2) 2 := by
  intro v hv
  apply ShortSpectralFixedCutoff.support_subset
  intro h
  exact hv (by simp [clipped,h])

lemma clipped_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ) {v : ℝ} (hv : |v| ≤ 1) :
    clipped χ j l m σ s T Δ b Y₁ Y₂ X a v=physical χ j l m σ s T Δ b Y₁ Y₂ X a v := by
  simp only [clipped,ShortSpectralFixedCutoff.eq_one hv,Complex.ofReal_one,one_mul]

lemma contDiff_clipped {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ : ℝ) {s T Δ b X : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T)
    (hb : |b| ≤ T) (hX : 0<X) (Y₁ Y₂ : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) :=
  (Complex.ofRealCLM.contDiff.comp ShortSpectralFixedCutoff.smooth).mul
    (contDiff_physical χ j l m σ hs hΔ hDT hb hX Y₁ Y₂ a)

/-- The actual fixed-cutoff packet has a sharp supremum and globally integrable scaled derivative envelope. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ X : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 1 ≤ X → a∈A → ∀ v,
      ‖clipped χ j l m σ s T Δ b Y₁ Y₂ X a v‖ ≤ C*X^(-3/2 : ℝ) ∧
      ‖deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) v‖ ≤
        C*Δ*X^(-3/2 : ℝ)/(1+Δ*|v|)^2 := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortGaussianPhysical.exists_bound (-2) 2 hA 2 j l m
  obtain ⟨D,hD,hd⟩ := ShortSpectralFixedCutoff.exists_deriv_bound
  refine ⟨C*(D+2),by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha v
  have hX0 : 0<X := by linarith
  have hDT' : Δ ≤ T := by nlinarith
  have hxp : 0<X^(-3/2 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hden : 0<(1+Δ*|v|)^2 := by positivity
  by_cases hv : v∈Icc (-2) 2
  · obtain ⟨hval,hder⟩ := hb χ σ s T Δ b Y₁ Y₂ X a hσ hs hΔ hDT hbt hX ha v hv
    have hcut : ‖(ShortSpectralFixedCutoff.cutoff v:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_of_nonneg (ShortSpectralFixedCutoff.nonneg v)]
      exact ShortSpectralFixedCutoff.le_one v
    have hphys := contDiff_physical χ j l m σ hs hΔ hDT' hbt.le hX0 Y₁ Y₂ a
    constructor
    · rw [clipped,norm_mul]
      have h := mul_le_mul hcut hval (norm_nonneg _) zero_le_one
      apply h.trans
      rw [one_mul]
      have hden1 : 1 ≤ (1+Δ*|v|)^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ Δ) (abs_nonneg v)]
      calc
        _ ≤ C*X^(-3/2 : ℝ) := div_le_self (by positivity) hden1
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith : C ≤ C*(D+2)) hxp.le
    · have hc : HasDerivAt (fun w => (ShortSpectralFixedCutoff.cutoff w:ℂ))
          ((deriv ShortSpectralFixedCutoff.cutoff v:ℝ):ℂ) v :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v
          (ShortSpectralFixedCutoff.smooth.differentiable (by simp) v).hasDerivAt
      have he := (hc.mul (hphys.differentiable (by simp) v).hasDerivAt).deriv
      change deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) v=_ at he
      rw [he]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul,Complex.norm_real]
      have hd' : |deriv ShortSpectralFixedCutoff.cutoff v| ≤ D := by simpa only [Real.norm_eq_abs] using hd v
      apply (add_le_add (mul_le_mul hd' hval (norm_nonneg _) hD.le)
        (mul_le_mul hcut hder (norm_nonneg _) zero_le_one)).trans
      calc
        _ = C*(D+Δ)*X^(-3/2 : ℝ)/(1+Δ*|v|)^2 := by ring
        _ ≤ C*((D+2)*Δ)*X^(-3/2 : ℝ)/(1+Δ*|v|)^2 := by gcongr; nlinarith
        _ = _ := by ring
  · have hz : clipped χ j l m σ s T Δ b Y₁ Y₂ X a v=0 := by
      by_contra hn
      exact hv (support_clipped χ j l m σ s T Δ b Y₁ Y₂ X a hn)
    have hdz : deriv (clipped χ j l m σ s T Δ b Y₁ Y₂ X a) v=0 := by
      by_contra hn
      exact hv ((closure_minimal (support_clipped χ j l m σ s T Δ b Y₁ Y₂ X a) isClosed_Icc)
        (support_deriv_subset hn))
    rw [hz,hdz,norm_zero]
    constructor <;> positivity

end DirichletWeylBound.AdmissibleShortGaussianCutoff
