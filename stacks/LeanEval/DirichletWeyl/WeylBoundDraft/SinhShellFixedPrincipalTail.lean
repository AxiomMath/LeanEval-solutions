module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellRestrictedSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveIntervalCutoffLogJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhShellFixedPrincipalTail
open ProductMellin AnisotropicHMellin SinhShellCoefficientMass

/-- A single scalar tail threshold works for all decay orders for any fixed synthesis
cutoff. This bounds the literal omitted principal spectrum, uniformly in larger thresholds. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(Kcut : ℝ)(hKcut : 1≤Kcut)
    (c ε : ℝ)(hc : 0<c)(hε : 0<ε) :
    ∃W : ℝ,1≤W ∧ ∀M A j l m : ℕ,∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀p : P,∀σ s T Δ b Y₁ Y₂ u r R U : ℝ,∀a : Fin 3→ℝ,
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r → 1≤U →
      ∀L : Fin 4→ℝ,(∀i,0<L i) → ∀ξ D : ℝ,W≤D →
      let E := coefficient F p (PositiveIntervalCutoff.cutoff (1/Kcut) Kcut) χ j l m σ s T Δ b Y₁ Y₂ u r R U a
      ‖AnisotropicPrincipalProfile.error χ
        (PhysicalSpectrumRestriction.spectrum L E (fun _=>1+c) ξ (Icc (-(D*(T*r))) (D*(T*r)))ᶜ) (fun _=>1+c)‖≤
        C*(q:ℝ)^ε*r*(Real.exp u)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U*(∏i,L i^(1+c))/(T*r)^A := by
  obtain ⟨u₀,u₁,B,hu,hB,hsupp,hjets⟩ := PositiveIntervalCutoffLogJets.exists_data Kcut hKcut 5
  obtain ⟨K,hK,hb⟩ := SinhShellRestrictedSpectrum.exists_principal_bound F hu c ε hc hε
  refine ⟨4*K,by linarith,?_⟩
  intro M A j l m
  obtain ⟨C,hC,hb⟩ := hb M A j l m
  refine ⟨C*B,by positivity,?_⟩
  intro q iq hq χ hχ p σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ D hD
  have hoff (y : ℝ)(hy : y∈(Icc (-(D*(T*r))) (D*(T*r)))ᶜ) :
      K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y := by
    right;left
    have hab : D*(T*r) < |y| := lt_of_not_ge (fun h=>hy (abs_le.mp h))
    calc
      _ = (4*K)*(T*r) := by ring
      _ ≤ D*(T*r) := mul_le_mul_of_nonneg_right hD (by linarith only [hTr])
      _ ≤ |y| := hab.le
  exact (hb _ (PositiveIntervalCutoff.contDiff _ _) hsupp B (by linarith only [hB]) hjets
    p q hq χ hχ σ s T Δ b Y₁ Y₂ u r R U a hσ hs hΔ hDT hbt hr hr1 hR hTr hU L hL ξ (Icc (-(D*(T*r))) (D*(T*r)))ᶜ
    measurableSet_Icc.compl hoff).trans_eq (by ring)

end DirichletWeylBound.SinhShellFixedPrincipalTail
