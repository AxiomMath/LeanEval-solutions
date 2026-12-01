module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientRealWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCompactEnvelope
open ProductMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- One all-y radial coefficient bound holds on every real contour in a fixed compact
set. Any fixed smooth scalar cutoff can be chosen by synthesis before this estimate. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)
    (S : Set (Fin 4→ℝ))(hS : IsCompact S)(M N J j l m : ℕ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀ρ∈S,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U y : ℝ)
      (a : Fin 3→ℝ)(t : Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      (1+‖t‖)^J*‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ t) y‖≤
        C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)/(1+|y|/(T*r))^N := by
  obtain ⟨C,hC,hc⟩ := SinhShellCoefficientEnvelope.exists_bound
    (UniformLogProfileCompactMultiplier.realWeight F S hS) 0 M N J j l m hu
  refine ⟨C,hC,?_⟩
  intro η hη hsupp B hB hj p ρ hρ q χ σ s T Δ b Y₁ Y₂ u r R U y a t hσ hs hΔ hDT hbt hr hr1 hR hTr hU
  have hh := hc η hη hsupp B hB hj (p,⟨ρ,hρ⟩) χ σ s T Δ b Y₁ Y₂ u r R U y a t
    hσ hs hΔ hDT hbt hr hr1 hR hTr hU
  rw [SinhShellCoefficientRealWeight.coefficient] at hh
  exact hh

end DirichletWeylBound.SinhShellCompactEnvelope
