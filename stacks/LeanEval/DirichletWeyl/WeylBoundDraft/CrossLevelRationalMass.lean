module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteIndexOrbitMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CrossLevelRationalSubgroup

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CrossLevelRationalMass
open MeasureTheory HyperbolicQuotient CrossLevelRationalSubgroup
open scoped Pointwise ENNReal MatrixGroups
variable {q N : ℕ} [NeZero q] [NeZero N]

/-- Explicit coarse rational-commensurator coefficient; it is independent of the character and vector. -/
def coefficient (q N : ℕ) (g : GL (Fin 2) ℚ) : ℕ := (subgroup q N g).index

/-- Global mass bound on the image of the ORIGINAL noncompact congruence domain. -/
theorem image_le (g : GL (Fin 2) ℚ) (f : UpperHalfPlane → ℝ≥0∞)
    (hm : Measurable f) (hi : ∀ γ : effectiveGamma0 q, ∀ z, f (γ • z) = f z) :
    (∫⁻ z in real g • gamma0Domain N, f z) ≤ coefficient q N g * ∫⁻ z in gamma0Domain q, f z :=
  FiniteIndexOrbitMass.lintegral_le (subgroup q N g) (gamma0Domain_fundamental q)
    ((measurableSet_gamma0Domain N).const_smul (real g)) (disjoint_image q N g) f hm hi

/-- The literal rational pullback has mass bounded by the finite-index quotient multiplicity. -/
theorem pullback_le (g : GL (Fin 2) ℚ) (f : UpperHalfPlane → ℝ≥0∞)
    (hm : Measurable f) (hi : ∀ γ : effectiveGamma0 q, ∀ z, f (γ • z) = f z) :
    (∫⁻ z in gamma0Domain N, f (real g • z)) ≤ coefficient q N g * ∫⁻ z in gamma0Domain q, f z := by
  rw [(measurePreserving_smul (real g) volume).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f (gamma0Domain N)]
  exact image_le g f hm hi

end DirichletWeylBound.CrossLevelRationalMass
