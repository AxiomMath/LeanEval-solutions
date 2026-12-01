module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformInnerEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.FixedExponentialMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortUniformLowerTail
open AdmissibleShortTransverseGeometry GaussianTransverseChart AdmissibleShortTransverseTransform

/-- Genuine arbitrary small-frequency saving for the actual transverse transform.
The scalar cutoff is fixed; no spectral support or F-bound is assumed. -/
theorem exists_bound {Q : Type*} (F : UniformLogProfileFamily Q)
    {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hηs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁))
    (ρ : Fin 4 → ℝ) (v₀ v₁ : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N A j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀α : Q,∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ)
      (P c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      1≤|P| → |y|≤Real.exp u₀*|P|/2 → 0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport (F.value α),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,
      (1+‖t‖)^N*‖transform χ j l m (F.value α) κ η amp P c σ s T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖ ≤
        C*‖amp‖*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖)*(1+|P|+|y|)^(-(A:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortUniformInnerEnvelope.exists_length_bound F ρ v₀ v₁ hS N j l m
  obtain ⟨K,hK,hk⟩ := FixedExponentialMultiplier.exists_lower_tail hη hu hηs A
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro α κ hκ hκc hκs q χ amp P c σ s T Δ b u r₁ r₂ y a hP hy hc hσ hs hΔ hDT hbT hpar t
  have hinner := hb α κ hκ hκc hκs χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbT hpar t
  have hkernel := hk P y hP hy
  have hmass : 0≤∫v : ℝ,‖κ v‖ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    _ = ‖amp‖*‖ShortExponentialMultiplier.kernel η P y‖*((1+‖t‖)^N*
        ‖CompactLogMellin.transform (density χ j l m (F.value α) κ c σ s T Δ b u r₁ r₂ a y) (ProductMellin.verticalLine ρ t)‖) := by
      simp only [transform,norm_mul];ring
    _ ≤ ‖amp‖*(K*(1+|P|+|y|)^(-(A:ℝ)))*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hkernel (norm_nonneg _)) hinner (by positivity) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortUniformLowerTail
