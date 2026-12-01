module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientContinuity
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalUpperTailMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffsetRadialPower

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOffResonantMass
open ProductMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- The actual sinh coefficient has arbitrary inverse-(Tr) joint mass on any measurable
small-y, upper-y or sign-nonstationary region, including all polynomial shear weights.
This supplies actual principal truncation and small-y errors, not an assumed mass bound. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀M n A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀S : Set ℝ,MeasurableSet S → (∀y∈S,K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      Integrable (fun z : Space 4×ℝ=>(1+‖verticalLine ρ z.1‖+|z.2|)^n*
        ‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2‖)
        (volume.prod (volume.restrict S)) ∧
      (∫z : Space 4×ℝ,(1+‖verticalLine ρ z.1‖+|z.2|)^n*
        ‖coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2‖
        ∂volume.prod (volume.restrict S))≤
        C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/(T*r)^A := by
  obtain ⟨K,hK,hb⟩ := SinhShellOffResonantCoefficient.exists_bound F ρ hu
  refine ⟨K,hK,?_⟩
  intro M n A j l m
  obtain ⟨E,hE,he⟩ := hb M (n+A+2) (n+5) j l m
  obtain ⟨D,hD,hd⟩ := VerticalUpperTailMass.exists_bound ρ n A
  refine ⟨D*2^(n+A+2)*E,by positivity,?_⟩
  intro η hη hsupp B hB hj p q χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU S hS hoff
  let G : Space 4×ℝ→ℂ := fun z=>coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a (verticalLine ρ z.1) z.2
  have hG : Continuous G := (SinhShellCoefficientContinuity.joint F p ρ hη hsupp χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R U hr a).continuous
  let W := E*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U
  have hW : 0≤W := by dsimp [W];positivity
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  obtain ⟨hi,hbound⟩ := hd G hG (2^(n+A+2)*W) (T*r) 1 (by positivity) (by positivity) le_rfl S hS (by
    intro t y hy
    calc
      _ ≤ W/(T*r+|y|)^(n+A+2) := he η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U y a t
        hσ hs hΔ hDT hbt hr hr1 hR hU (hoff y hy)
      _ ≤ (2^(n+A+2)*W)*(1+T*r+|y|)^(-((n+A+2:ℕ):ℝ)) := OffsetRadialPower.bound hTr hW y (n+A+2)
      _ = _ := by rw [one_mul])
  exact ⟨hi,hbound.trans_eq (by dsimp [W];ring)⟩

end DirichletWeylBound.SinhShellOffResonantMass
