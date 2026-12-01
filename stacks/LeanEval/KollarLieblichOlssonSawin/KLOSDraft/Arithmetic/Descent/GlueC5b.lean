module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.FiniteKernel

set_option maxSynthPendingDepth 3

/-!
# G3glue-C5b: the equalizer locus is closed (see `blueprint/B-LNT-G3-glueC.md`)

For `ψ₁ ψ₂ : X × Spec A ⟶ J` (`J` an abelian scheme over `Spec A`, `A` smooth over `K`), the set of
`x ∈ X` such that `ψ₁ = ψ₂` on the whole fibre over `x` is closed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory MonObj KLOS.Neron KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.Glue

/-- **Abstract fact.** For an open map `p : W ⟶ X` and a closed `E ⊆ W`, the set of `x` whose whole
fibre lies in `E` is closed. -/
theorem isClosed_fibre_subset {W X : Scheme.{u}} (p : W ⟶ X) (hp : IsOpenMap p) {E : Set W}
    (hE : IsClosed E) : IsClosed {x : X | ∀ w : W, p w = x → w ∈ E} := by
  have : {x : X | ∀ w : W, p w = x → w ∈ E} = (p '' Eᶜ)ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · intro h w hw hpw
      exact hw (h w hpw)
    · intro h w hw
      by_contra hc
      exact h w hc hw
  rw [this]
  exact (hp _ hE.isOpen_compl).isClosed_compl

/-- the projection `X × Spec A ⟶ X`. -/
abbrev projFst {K : Type u} [Field K] (A : Type u) [CommRing A] [Algebra K A]
    (X : Over (Spec (CommRingCat.of K))) : ((baseChangeFun K A).obj X).left ⟶ X.left :=
  pullback.fst X.hom (specStruct K A)

/-- The projection `X × Spec A ⟶ X` is universally open (flat and of finite presentation). -/
instance universallyOpen_projFst {K : Type u} [Field K] (A : Type u) [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] (X : Over (Spec (CommRingCat.of K))) :
    UniversallyOpen (projFst A X) := by
  haveI : UniversallyOpen (specStruct K A) := by
    unfold specStruct
    haveI : Algebra.FinitePresentation K A := inferInstance
    haveI : Module.Flat K A := inferInstance
    infer_instance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback X.hom (specStruct K A)).flip ‹_›

/-- The locus `E ⊆ X × Spec A` where `ψ₁ = ψ₂` (points where `ψ₁ * ψ₂⁻¹` hits the unit section). -/
def eqLocus {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {X : Over (Spec (CommRingCat.of K))} {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    (ψ₁ ψ₂ : (baseChangeFun K A).obj X ⟶ J) : Set ((baseChangeFun K A).obj X).left :=
  {w | (ψ₁ * ψ₂⁻¹).left w ∈ Set.range η[J].left}

theorem isClosed_eqLocus {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    {X : Over (Spec (CommRingCat.of K))} {J : Over (Spec (CommRingCat.of A))} [GrpObj J]
    [IsSeparated J.hom] (ψ₁ ψ₂ : (baseChangeFun K A).obj X ⟶ J) :
    IsClosed (eqLocus ψ₁ ψ₂) :=
  (isClosedImmersion_unit J).isClosedEmbedding.isClosed_range.preimage (ψ₁ * ψ₂⁻¹).left.continuous

/-- **(C5b)** the set of `x ∈ X` over which `ψ₁ = ψ₂` on the whole fibre `{x} × Spec A` is closed. -/
theorem eqLocus_closed {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] {X : Over (Spec (CommRingCat.of K))}
    {J : Over (Spec (CommRingCat.of A))} [GrpObj J] [IsCommMonObj J] [IsAbelianScheme J]
    (ψ₁ ψ₂ : (baseChangeFun K A).obj X ⟶ J) :
    IsClosed {x : X.left | ∀ w, projFst A X w = x → w ∈ eqLocus ψ₁ ψ₂} := by
  haveI : IsSeparated J.hom := ‹IsAbelianScheme J›.toIsProper.toIsSeparated
  exact isClosed_fibre_subset _ (Scheme.Hom.isOpenMap _) (isClosed_eqLocus ψ₁ ψ₂)

end KLOS.Descent.Glue
end
