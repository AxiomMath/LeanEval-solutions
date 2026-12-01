module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalError
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntervalCutoffLogJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellFixedPrincipalError
open ProductMellin AnisotropicHMellin ExponentialPhaseMellin SinhShellCoefficientMass

/-- Fixed synthesis cutoffs satisfy the actual arbitrary inverse-(Tr) contour bound.
The cutoff is chosen before the real contour or any decay order. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(Kcut : ℝ)(hKcut : 1≤Kcut)(c ε : ℝ)
    (hc : 0<c)(hc2 : c<1/2)(hε : 0<ε) :
    ∃K : ℝ,1≤K ∧ ∀W : ℝ,0≤W → ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀p : P,∀σ s T Δ b Y₁ Y₂ u r R U : ℝ,∀a : Fin 3→ℝ,
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 2*K≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ : ℝ,
      let E := coefficient F p (PositiveIntervalCutoff.cutoff (1/Kcut) Kcut) χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      let G := PhysicalPrincipalAmplitude.amplitude q L ξ E
      ‖AnisotropicPrincipalShift.remainder χ L G (1-c) (1+c) (T*r/(2*K)) 1 (W*(T*r))‖≤
        C*(q:ℝ)^(c+ε)*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*r*(Real.exp u)^(-3/2:ℝ)/
          (1+Δ*r/2)^M/Real.sqrt U/(T*r)^A := by
  obtain ⟨u₀,u₁,B,hu,hB,hsupp,hjets⟩ := PositiveIntervalCutoffLogJets.exists_data Kcut hKcut 5
  obtain ⟨K,hK,hb⟩ := SinhShellPrincipalError.exists_bound F c ε hc hc2 hε hu
  refine ⟨K,hK,?_⟩
  intro W hW M A j l m
  obtain ⟨C,hC,hb⟩ := hb W hW M A j l m
  refine ⟨C*B,by positivity,?_⟩
  intro q iq hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ
  exact (hb _ (PositiveIntervalCutoff.contDiff _ _) hsupp B (by linarith only [hB]) hjets
    q hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ).trans_eq (by ring)

end DirichletWeylBound.SinhShellFixedPrincipalError
