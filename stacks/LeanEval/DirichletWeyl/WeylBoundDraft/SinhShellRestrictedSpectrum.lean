module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellOffResonantMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumRestriction
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalRightSpectrum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellRestrictedSpectrum
open ProductMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- Literal physical spectrum of the original sinh coefficient restricted to S;
all dilation factors and the original residual character are retained. -/
def spectrum {P : Type*}(F : UniformLogProfileFamily P)(p : P)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ)(L ρ : Fin 4→ℝ)(ξ : ℝ)(S : Set ℝ) : Space 4→ℂ :=
  PhysicalSpectrumRestriction.spectrum L
    (coefficient F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a) ρ ξ S

/-- Actual scalar-restricted physical spectrum has arbitrary inverse-(Tr) L1 saving,
uniformly in the residual character and original Mellin dilation. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {u₀ u₁ : ℝ}(hu : u₀<u₁) :
    ∃K : ℝ,1≤K ∧ ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R U : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ : ℝ,∀S : Set ℝ,MeasurableSet S →
      (∀y∈S,K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      Integrable (spectrum F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a L ρ ξ S) ∧
      (∫t : Space 4,‖spectrum F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a L ρ ξ S t‖)≤
        C*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U*(∏i,L i^(ρ i))/(T*r)^A := by
  obtain ⟨K,hK,hb⟩ := SinhShellOffResonantMass.exists_bound F ρ hu
  refine ⟨K,hK,?_⟩
  intro M A j l m
  obtain ⟨C,hC,hc⟩ := hb M 0 A j l m
  refine ⟨C,hC,?_⟩
  intro η hη hsupp B hB hj p q χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ S hS hoff
  obtain ⟨hi,hm⟩ := hc η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU S hS hoff
  simp only [pow_zero,one_mul] at hi hm
  have hG := (SinhShellCoefficientContinuity.joint F p ρ hη hsupp χ j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R U hr a).continuous
  obtain ⟨his,hbound⟩ := PhysicalSpectrumRestriction.integrable_mass L hL _ ρ ξ S hG hi
  refine ⟨his,hbound.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hm (Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (hL i).le _))).trans_eq (by ring)

/-- The true right-line principal functional of the omitted or nonstationary sinh
spectrum inherits the saving, without any prime-field cancellation hypothesis. -/
theorem exists_principal_bound {P : Type*}(F : UniformLogProfileFamily P)
    {u₀ u₁ : ℝ}(hu : u₀<u₁)(c ε : ℝ)(hc : 0<c)(hε : 0<ε) :
    ∃K : ℝ,1≤K ∧ ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀η : ℝ→ℂ,ContDiff ℝ ∞ η → Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁) →
    ∀B : ℝ,0≤B → (∀k≤5,∀z∈Icc u₀ u₁,‖iteratedDeriv k (logAmplitude η) z‖≤B) →
    ∀p : P,∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀σ s T Δ b Y₁ Y₂ u r R U : ℝ,∀a : Fin 3→ℝ,
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ : ℝ,∀S : Set ℝ,MeasurableSet S →
      (∀y∈S,K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      ‖AnisotropicPrincipalProfile.error χ
        (spectrum F p η χ j l m σ s T Δ b Y₁ Y₂ u r R U a L (fun _=>1+c) ξ S) (fun _=>1+c)‖≤
        C*(q:ℝ)^ε*B*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U*(∏i,L i^(1+c))/(T*r)^A := by
  obtain ⟨K,hK,hb⟩ := exists_bound F (fun _=>1+c) hu
  obtain ⟨D,hD,hd⟩ := PrincipalRightSpectrum.exists_bound c ε hc hε
  refine ⟨K,hK,?_⟩
  intro M A j l m
  obtain ⟨C,hC,hb⟩ := hb M A j l m
  refine ⟨D*C,by positivity,?_⟩
  intro η hη hsupp B hB hj p q iq hq χ hχ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ S hS hoff
  obtain ⟨hi,hm⟩ := hb η hη hsupp B hB hj p χ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ S hS hoff
  exact (hd q hq χ hχ _ hi.norm).trans
    ((mul_le_mul_of_nonneg_left hm (by positivity : 0≤D*(q:ℝ)^ε)).trans_eq (by ring))

end DirichletWeylBound.SinhShellRestrictedSpectrum
