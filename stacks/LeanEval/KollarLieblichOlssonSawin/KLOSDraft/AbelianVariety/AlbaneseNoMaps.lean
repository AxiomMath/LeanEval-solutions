module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseNoMapsDescent

set_option maxSynthPendingDepth 3

/-!
# Abelian varieties receive no non-constant maps from projective space (node AV-E3)

For an abelian variety `B` over a field `K`, every morphism `ℙᵐ_K ⟶ B` over `K` is constant (on
the underlying points).

**Route.** This is Mumford's rigidity argument rather than the degree/finite-étale argument
sketched in `blueprint/B-AV-albanese.md`.  The group `𝔸ᵐ` acts on `ℙᵐ` by the translations
`xₖ ↦ xₖ + aₖ x₀` and `ℙᵐ` is proper, so the rigidity lemma (`AlbaneseRigidity.lean`) applied to
`(a, x) ↦ g(a·x) · g(x)⁻¹`, which is trivial on the fibre `a = 0` and at a point of the fixed
hyperplane `x₀ = 0`, shows `g(a·x) = g(x)` over an algebraically closed field
(`AlbaneseNoMapsCore.lean`).  On the chart `D₊(x₀) ≅ 𝔸ᵐ` this makes `g` constant
(`AlbaneseTranslChart.lean`), hence constant everywhere by density.  The general case is reduced
to the algebraic closure of `K` by base change (`AlbaneseNoMapsDescent.lean` and below).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

/-- **There are no non-constant morphisms from projective space to an abelian variety.** -/
theorem eq_of_projectiveSpace_hom (K : Type u) [Field K] (B : Over (Spec (.of K))) [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety K B] (m : ℕ)
    (g : projectiveSpaceOver m (Spec (.of K)) ⟶ B.left)
    (hg : g ≫ B.hom = projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K))
    (x y : projectiveSpaceOver m (Spec (.of K))) : g x = g y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hinj : Function.Injective (projectiveSpaceOver 0 (Spec (.of K)) ↘ Spec (.of K)) :=
      (projectiveSpaceOver 0 (Spec (.of K)) ↘ Spec (.of K)).injective
    rw [hinj (Subsingleton.elim _ _ : (projectiveSpaceOver 0 (Spec (.of K)) ↘ Spec (.of K)) x =
      (projectiveSpaceOver 0 (Spec (.of K)) ↘ Spec (.of K)) y)]
  · let K' := AlgebraicClosure K
    let f : Spec (.of K') ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K K'))
    let B' : Over (Spec (.of K')) := (Over.pullback f).obj B
    have hBs : IsSeparated B'.hom := inferInstanceAs (IsSeparated (pullback.snd B.hom f))
    have hBf : LocallyOfFiniteType B'.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd B.hom f))
    let π := projectiveSpaceOverMap m f
    have hπ := isPullback_projectiveSpaceOverMap m f
    have hf : Surjective f :=
      ⟨Function.surjective_to_subsingleton (α := Spec (.of K')) (β := Spec (.of K)) _⟩
    have hπs : Surjective π := MorphismProperty.of_isPullback hπ.flip hf
    let g' : projectiveSpaceOver m (Spec (.of K')) ⟶ B'.left :=
      pullback.lift (π ≫ g) (projectiveSpaceOver m (Spec (.of K')) ↘ Spec (.of K'))
        (by rw [Category.assoc, hg]; exact hπ.w)
    have hg' : g' ≫ B'.hom = projectiveSpaceOver m (Spec (.of K')) ↘ Spec (.of K') :=
      pullback.lift_snd _ _ _
    have hgg : g' ≫ pullback.fst B.hom f = π ≫ g := pullback.lift_fst _ _ _
    obtain ⟨x', rfl⟩ := hπs.surj x
    obtain ⟨y', rfl⟩ := hπs.surj y
    have key := eq_of_projectiveSpace_hom_of_isAlgClosed K' B' m hm g' hg' x' y'
    have e1 : g (π x') = pullback.fst B.hom f (g' x') := (congrArg (fun h => h x') hgg).symm
    have e2 : g (π y') = pullback.fst B.hom f (g' y') := (congrArg (fun h => h y') hgg).symm
    rw [e1, e2, key]

end KLOS.AV

end
