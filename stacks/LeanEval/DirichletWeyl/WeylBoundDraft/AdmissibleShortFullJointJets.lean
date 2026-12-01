module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.ProductMixedJetNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullJointJets
open AdmissibleShortFullLogGaussianParameters AdmissibleShortFullLogGaussianAmplitude

/-- The genuine eight-variable Gaussian jet, with a single uniform constant for every
order up to N. The constant precedes the character and all physical scales. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b v w r₁ r₂ : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → v∈Icc v₀ v₁ → a∈A →
      ∀ X : ℝ, 1 ≤ X → ∀ k ≤ N,
      ‖iteratedFDeriv ℝ k
        (fun x : ℝ × Param => AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b x.1 x.2)
        (Real.log X,parameters v a w r₁ r₂)‖ ≤ C*X^(-3/2 : ℝ)/(1+|w|)^M := by
  classical
  choose C hC hb using fun i : Fin (N+1) × Fin (N+1) =>
    AdmissibleShortFullLogGaussianParameters.exists_bound v₀ v₁ hA M i.1.val i.2.val j l m
  let D : ℝ := 1+∑ i, C i
  have hD : 0<D := by
    have hh : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
    dsimp [D]
    linarith
  have hCD (i : Fin (N+1) × Fin (N+1)) : C i ≤ D := by
    have hh : C i ≤ ∑ z, C z := Finset.single_le_sum (fun z _ => (hC z).le) (Finset.mem_univ i)
    dsimp [D]
    linarith
  refine ⟨2^N*D,by positivity,?_⟩
  intro q χ σ s T Δ b v w r₁ r₂ a hσ hs hΔ hDT hbt hv ha X hX k hk
  have hscale : 0 ≤ X^(-3/2 : ℝ)/(1+|w|)^M := by positivity
  have hf := AdmissibleShortFullLogGaussianBound.contDiff_packet χ j l m σ hs hΔ
    (by nlinarith : Δ≤T) hbt.le
  have H := ProductMixedJetNorm.norm_joint_le hf k (Real.log X) (parameters v a w r₁ r₂)
    (mul_nonneg hD.le hscale) (fun J n hJn => by
      let i : Fin (N+1) × Fin (N+1) := (⟨J,by omega⟩,⟨n,by omega⟩)
      have hh := hb i χ σ s T Δ b v w r₁ r₂ a hσ hs hΔ hDT hbt hv ha X hX
      apply hh.trans
      calc
        _ = C i * (X^(-3/2 : ℝ)/(1+|w|)^M) := by ring
        _ ≤ D * (X^(-3/2 : ℝ)/(1+|w|)^M) := mul_le_mul_of_nonneg_right (hCD i) hscale)
  apply H.trans
  calc
    _ ≤ 2^N*(D*(X^(-3/2 : ℝ)/(1+|w|)^M)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk)
        (mul_nonneg hD.le hscale)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortFullJointJets
