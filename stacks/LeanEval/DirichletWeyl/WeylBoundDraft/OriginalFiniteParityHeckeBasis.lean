module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InvolutionEigenvalue
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalNormalizedHeckeResolvent
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionEigenspace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFiniteParityHeckeBasis
open OriginalNormalizedHecke OriginalCuspidalEigenspace CuspidalZeroModeClosed
variable {q : ℕ} [NeZero q]

/-- The sole integration prerequisite: genuine original reflection and prime Hecke commute. -/
def ReflectionCommutes (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ p : OriginalNormalizedHecke.Prime q, (ReflectionEigenspace.restricted χ).comp (operator χ p) =
    (operator χ p).comp (ReflectionEigenspace.restricted χ)

/-- The actual finite-space family includes the original reflection at `none`. -/
def family (χ : DirichletCharacter ℂ q) (L : NNReal) :
    Option (OriginalNormalizedHecke.Prime q) → space χ L →ₗ[ℂ] space χ L
  | none => ReflectionEigenspace.spaceMap χ L
  | some p => (OriginalFiniteHeckeBasis.restriction χ
      (OriginalNormalizedHeckeResolvent.commutes χ) L p).toLinearMap

lemma symmetric (χ : DirichletCharacter ℂ q) (L : NNReal)
    (p : Option (OriginalNormalizedHecke.Prime q)) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := space χ (L:ℝ)) (family χ L p) := by
  cases p with
  | none =>
    intro f g
    exact ReflectionEigenspace.restricted_symmetric χ f.val g.val
  | some p => exact OriginalFiniteHeckeBasis.symmetric χ _ L p

lemma commute (χ : DirichletCharacter ℂ q) (hR : ReflectionCommutes χ) (L : NNReal)
    (p l : Option (OriginalNormalizedHecke.Prime q)) : Commute (family χ L p) (family χ L l) := by
  have mixed (p : OriginalNormalizedHecke.Prime q) :
      Commute (family χ L none) (family χ L (some p)) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact congrArg (fun T : closedSubmodule χ →L[ℂ] closedSubmodule χ => T f.val) (hR p)
  cases p with
  | none =>
    cases l with
    | none => exact Commute.refl _
    | some l => exact mixed l
  | some p =>
    cases l with
    | none => exact (mixed p).symm
    | some l => exact OriginalFiniteHeckeBasis.commute χ _ L p l

/-- Every actual finite original Laplacian space admits an ONB of simultaneous prime-Hecke and
reflection eigenvectors. The exact external commutation obligation is explicit at this helper. -/
theorem exists_basis (χ : DirichletCharacter ℂ q) (hR : ReflectionCommutes χ) (L : NNReal) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (space χ L))) ℂ (space χ L),
      ∃ (μ : OriginalNormalizedHecke.Prime q → Fin (Module.finrank ℂ (space χ L)) → ℝ)
        (parity : Fin (Module.finrank ℂ (space χ L)) → ℝ),
      (∀ p j, operator χ p (b j).val = (μ p j:ℂ) • (b j).val) ∧
      (∀ j, ReflectionEigenspace.restricted χ (b j).val = (parity j:ℂ) • (b j).val) ∧
      ∀ j, parity j = 1 ∨ parity j = -1 := by
  let : FiniteDimensional ℂ (space χ (L:ℝ)) := finiteDimensional χ L.property
  let T : Option (OriginalNormalizedHecke.Prime q) → space χ (L:ℝ) →ₗ[ℂ] space χ (L:ℝ) := family χ L
  obtain ⟨b,μ,hμ⟩ := SimultaneousOrthonormalBasis.exists_basis (E := space χ (L:ℝ)) T
    (symmetric χ L) (commute χ hR L)
  refine ⟨b,fun p => μ (some p),μ none,?_,?_,?_⟩
  · intro p j
    exact congrArg Subtype.val (hμ (some p) j)
  · intro j
    exact congrArg Subtype.val (hμ none j)
  · intro j
    have hv : b j ≠ 0 := b.orthonormal.ne_zero j
    have hp := InvolutionEigenvalue.eq_one_or_neg_one (ReflectionEigenspace.spaceMap χ L)
      (ReflectionEigenspace.spaceMap_involutive χ L) hv (hμ none j)
    rcases hp with hp | hp
    · exact Or.inl (by exact_mod_cast hp)
    · exact Or.inr (by exact_mod_cast hp)

end DirichletWeylBound.OriginalFiniteParityHeckeBasis
