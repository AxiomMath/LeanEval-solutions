module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCompactEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientEntire
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellPrincipalContourEnvelope
open ProductMellin AnisotropicHMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- Genuine joint continuity, coordinate holomorphy and one uniform radial bound
on the whole closed rectangle of contours for the original sinh principal amplitude. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(c : ℝ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁)(M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ : ℝ,
      let E := coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
      (∀ρ,Continuous (fun z : Space×ℝ=>G (verticalLine ρ z.1) z.2)) ∧
      (∀z y i,DifferentiableAt ℂ (fun w=>G (Function.update z i w) y) (z i)) ∧
      (∀ρ,(∀i,ρ i∈Icc (1-c) (1+c))→∀t : Space,∀y : ℝ,
        (1+‖t‖)^(14+N)*‖G (verticalLine ρ t) y‖≤
          C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/Real.sqrt (T*r)) := by
  let J : Set (Fin 4→ℝ) := Icc (fun _=>1-c) (fun _=>1+c)
  obtain ⟨C,hC,hb⟩ := SinhShellCompactEnvelope.exists_bound F J isCompact_Icc M 0 (14+N) j l m hu
  refine ⟨C,hC,?_⟩
  intro η hη hsupp B hB hj p q iq χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ
  dsimp only
  have hΔT : Δ≤T := by nlinarith only [hΔ,hDT]
  refine ⟨?_,?_,?_⟩
  · intro ρ
    exact PhysicalPrincipalAmplitude.continuous q L ξ _ ρ
      (SinhShellCoefficientContinuity.joint F p ρ hη hsupp χ j l m σ hs hΔ hΔT hbt.le Y₁ Y₂ u R U hr a).continuous
  · intro z y i
    exact PhysicalPrincipalAmplitude.differentiableAt_coordinate q L ξ _ z y i
      ((SinhShellCoefficientEntire.differentiable_update F p η χ j l m σ hs hΔ hΔT hbt.le Y₁ Y₂ u R U hr a z y i) (z i))
  · intro ρ hρ t y
    rw [PhysicalPrincipalAmplitude.norm_amplitude q L hL]
    have hρJ : ρ∈J := ⟨fun i=>(hρ i).1,fun i=>(hρ i).2⟩
    simpa only [pow_zero,div_one] using hb η hη hsupp B hB hj p ρ hρJ χ σ s T Δ b Y₁ Y₂ u r R U y a t
      hσ hs hΔ hDT hbt hr hr1 hR hTr hU

end DirichletWeylBound.SinhShellPrincipalContourEnvelope
