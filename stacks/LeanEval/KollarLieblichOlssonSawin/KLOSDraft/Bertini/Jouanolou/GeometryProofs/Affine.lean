module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.Pencil
public import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

set_option maxSynthPendingDepth 3

/-!
# Points with affine closure neighbourhood in proper schemes

For a proper `k`-scheme `X`, a point whose closure is contained in an affine open is a closed
point (the closure is proper and affine over `k`, hence finite).  Used in node N5a of the
Jouanolou irreducibility argument (see `Jouanolou/Main.lean`).

## Main results
* `KLOS.Bertini.Jouanolou.Affine.isClosed_singleton_of_closure_subset` : if `closure {x} ⊆ U` with
  `U` affine open, then `{x}` is closed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order CategoryTheory.Limits TopologicalSpace

universe u

namespace KLOS.Bertini.Jouanolou.Affine

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- A point of a proper `k`-scheme whose closure lies in an affine open is closed. -/
theorem isClosed_singleton_of_closure_subset [IsProper f] {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hsub : closure ({x} : Set X) ⊆ U) : IsClosed ({x} : Set X) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set X))
  let ι := I.subschemeι
  have hrange : Set.range ι ⊆ Set.range U.ι := by
    have h1 : Set.range ι = closure ({x} : Set X) := by
      simp [ι, I, Scheme.IdealSheafData.range_subschemeι]
    rw [h1, Scheme.Opens.range_ι]
    exact hsub
  let g : I.subscheme ⟶ U := IsOpenImmersion.lift U.ι ι hrange
  have hg : g ≫ U.ι = ι := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion g := by
    haveI : IsClosedImmersion (g ≫ U.ι) := by rw [hg]; infer_instance
    exact IsClosedImmersion.of_comp g U.ι
  haveI : IsAffine U := hU
  haveI : IsAffine I.subscheme := isAffine_of_isAffineHom g
  haveI : IsProper (ι ≫ f) := inferInstance
  haveI : IsAffineHom (ι ≫ f) := inferInstance
  haveI : IsFinite (ι ≫ f) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hfin : (Scheme.Hom.appTop (ι ≫ f)).hom.Finite :=
    IsFinite.finite_app (ι ≫ f) ⊤ (isAffineOpen_top _)
  letI : Algebra k Γ(I.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop (ι ≫ f)).hom.toAlgebra
  haveI : Module.Finite k Γ(I.subscheme, ⊤) := by
    show RingHom.Finite _
    rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp hfin (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  haveI : IsArtinianRing Γ(I.subscheme, ⊤) := IsArtinianRing.of_finite k _
  haveI : DiscreteTopology (Spec Γ(I.subscheme, ⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(I.subscheme, ⊤)))
  haveI : DiscreteTopology I.subscheme :=
    (I.subscheme.isoSpec.hom.homeomorph.isEmbedding).discreteTopology
  let z : I.subscheme := ⟨x, subset_closure rfl⟩
  have hz : IsClosed ({z} : Set I.subscheme) := isClosed_discrete _
  have := ι.isClosedEmbedding.isClosedMap _ hz
  have hιz : ι z = x := rfl
  rwa [Set.image_singleton, hιz] at this

end KLOS.Bertini.Jouanolou.Affine
end
