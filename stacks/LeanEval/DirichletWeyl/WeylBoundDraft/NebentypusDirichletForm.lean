module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicDirichletForm
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.AutomorphicL2Equiv

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NebentypusDirichletForm
open HyperbolicQuotient CompactQuotientL2 WeightedGradientL2 WeightedTestForm
open WeightedCompactPoincare AutomorphicDirichletForm EffectiveNebentypus
open Filter
open scoped Topology
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

/-- The actual χ⁻² measurable section classes identify with the domain Hilbert space. -/
def sectionEquivalence : Quotient (AutomorphicL2Equiv.sectionSetoid (character χ)) ≃ DomainL2 q :=
  AutomorphicL2Equiv.equivalence (character χ)

/-- Actual χ⁻² automorphic compact-smooth test classes in the genuine hyperbolic quotient L². -/
abbrev TestDomain := testDomain (character χ) (norm_character χ)

/-- The actual Euclidean derivative energy on these quotient classes. -/
def energy (f g : TestDomain χ) : ℂ := form (character χ) (norm_character χ) f g

/-- The representative used by the form satisfies the original Γ₀ nebentypus law. -/
theorem representative_automorphic (f : TestDomain χ) (g : CongruenceSubgroup.Gamma0 q)
    (z : UpperHalfPlane) :
    wseries (character χ) (representative (character χ) (norm_character χ) f).val (g • z) =
      KloostermanCosets.nebentypus χ g *
        wseries (character χ) (representative (character χ) (norm_character χ) f).val z := by
  rw [← gamma0Projection_smul, wseries_smul, character_projection]

theorem dense [NeZero q] : Dense (TestDomain χ : Set (DomainL2 q)) :=
  dense_domain (character χ) (norm_character χ)

/-- Density and genuine form closability for the exact descended nebentypus. -/
theorem closable (f : ℕ → TestDomain χ)
    (hv : Tendsto (fun n => (f n).val) atTop (𝓝 0))
    (he : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (energy χ (f m - f n) (f m - f n)).re < ε) :
    Tendsto (fun n => (energy χ (f n) (f n)).re) atTop (𝓝 0) :=
  AutomorphicDirichletForm.closable (character χ) (norm_character χ) f hv he

end DirichletWeylBound.NebentypusDirichletForm
