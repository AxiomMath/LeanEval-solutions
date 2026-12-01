module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SimultaneousOrthonormalBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNormalizedHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspidalEigenspace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFiniteHeckeBasis
open OriginalNormalizedHecke OriginalCuspidalEigenspace CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- The exact original resolvent commutation property used by finite eigenspace restrictions. -/
def ResolventCommutes (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ p : OriginalNormalizedHecke.Prime q, (resolvent χ).comp (operator χ p) = (operator χ p).comp (resolvent χ)

/-- Actual finite eigenspace restriction; it is conditional only on the named original commutation obligation. -/
def restriction (χ : DirichletCharacter ℂ q) (hR : ResolventCommutes χ) (L : NNReal) (p : OriginalNormalizedHecke.Prime q) :
    space χ L →L[ℂ] space χ L :=
  (operator χ p).restrict (map_mem_of_commute χ L (operator χ p) (hR p))

theorem restriction_val (χ : DirichletCharacter ℂ q) (hR : ResolventCommutes χ)
    (L : NNReal) (p : OriginalNormalizedHecke.Prime q) (f : space χ L) :
    (restriction χ hR L p f).val = operator χ p f.val := rfl

/-- Symmetry is inherited from the actual original normalized operator. -/
theorem symmetric (χ : DirichletCharacter ℂ q) (hR : ResolventCommutes χ) (L : NNReal) (p : OriginalNormalizedHecke.Prime q) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := space χ (L:ℝ)) (restriction χ hR L p).toLinearMap := by
  intro f g
  exact OriginalNormalizedHecke.symmetric χ p f.val g.val

/-- The finite restrictions commute because the actual original Hecke maps commute. -/
theorem commute (χ : DirichletCharacter ℂ q) (hR : ResolventCommutes χ) (L : NNReal) (p l : OriginalNormalizedHecke.Prime q) :
    Commute (restriction χ hR L p).toLinearMap (restriction χ hR L l).toLinearMap := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change (restriction χ hR L p (restriction χ hR L l f)).val =
    (restriction χ hR L l (restriction χ hR L p f)).val
  simp only [restriction_val]
  exact congrArg (fun T : closedSubmodule χ →L[ℂ] closedSubmodule χ => T f.val)
    (OriginalNormalizedHecke.commute χ p l).eq

/-- Each actual original Laplacian eigenspace has a simultaneous Hecke orthonormal basis,
conditional on the one explicit original resolvent commutation obligation. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) (hR : ResolventCommutes χ) (L : NNReal) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (space χ L))) ℂ (space χ L),
      ∃ μ : OriginalNormalizedHecke.Prime q → Fin (Module.finrank ℂ (space χ L)) → ℝ,
        ∀ p j, operator χ p (b j).val = (μ p j:ℂ) • (b j).val := by
  let : FiniteDimensional ℂ (space χ (L:ℝ)) :=
    OriginalCuspidalEigenspace.finiteDimensional χ L.property
  let T : OriginalNormalizedHecke.Prime q → space χ L →ₗ[ℂ] space χ L :=
    fun p => (restriction χ hR L p).toLinearMap
  obtain ⟨b,μ,hμ⟩ := SimultaneousOrthonormalBasis.exists_basis (E := space χ L) T
    (symmetric χ hR L) (commute χ hR L)
  refine ⟨b,μ,?_⟩
  intro p j
  exact congrArg Subtype.val (hμ p j)

end DirichletWeylBound.OriginalFiniteHeckeBasis
