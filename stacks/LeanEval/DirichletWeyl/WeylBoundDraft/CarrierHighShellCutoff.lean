module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighShellUniform
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierShellCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierHighShellCutoff
open CarrierSlopeBounds

/-- Genuine high shells with a fixed physical outer cutoff, uniform over all shell radii. -/
theorem exists_bound {α β : ℝ} (hα : 0<α) (hβ : 0<β) (N : ℕ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ ψ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hinner : ∀w∈tsupport κ,1/2≤|w|) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ R X Xp ξ σ T Δ b Y₁ Y₂ : ℝ,∀a : Fin 3 → ℝ,
    0<R → R≤1/2 → 0<X → 1≤Xp → 1≤T → 1≤Δ → Δ^2≤T →
    T≤X*R → 4*T≤(lower α/2)*(X*R) → α*X≤ξ → ξ≤β*X → σ^2=1 → |b|=T → a∈S →
    ‖∫v : ℝ,(κ (v/R)*ψ v)*CoshResidualPhase.factor (σ*ξ) v*
      (ShortPacketIdentity.centerPhase (-1) b v*
        AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b Y₁ Y₂ Xp a v)‖≤
      C*Xp^(-3/2:ℝ)*R*(T/(X*R))^N*(Δ/T+X/T^2)^N := by
  obtain ⟨C,hC,hb⟩ := CarrierHighShellUniform.exists_bound hα hβ N hS j l m
  obtain ⟨A,hA,ha⟩ := CarrierShellCutoff.exists_bound hκ hψ hs N
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro q χ R X Xp ξ σ T Δ b Y₁ Y₂ a hR hRh hX hXp hT hΔ hDT hTR hhigh hξlo hξhi hσ hbt haS
  have hh := hb (CarrierShellCutoff.cutoff κ ψ R) (CarrierShellCutoff.smooth hκ hψ R)
    ((CarrierShellCutoff.support κ ψ R).trans hs)
    (fun w hw => hinner w (CarrierShellCutoff.tsupport_subset κ ψ R hw)) χ
    R X Xp ξ σ T Δ b Y₁ Y₂ A a hR hRh hX hXp hT hΔ hDT hTR hhigh hξlo hξhi hσ hbt haS hA.le
    (ha R ⟨hR.le,by linarith⟩)
  simpa only [CarrierShellCutoff.scaled κ ψ hR.ne'] using hh

end DirichletWeylBound.CarrierHighShellCutoff
