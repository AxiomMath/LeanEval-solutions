module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseNoMapsCore

set_option maxSynthPendingDepth 3

/-!
# Abelian varieties receive no non-constant maps from projective space (node AV-E3)

For an abelian variety `B` over a field `K`, every morphism `ℙᵐ_K ⟶ B` over `K` is constant (on
the underlying points).

**Route.** This is *not* the route sketched in the blueprint (degrees on `ℙ¹`, finite étale
`[N]`); it is Mumford's rigidity argument.  The group `𝔸ᵐ` acts on `ℙᵐ` by translations
`xₖ ↦ xₖ + aₖ x₀`, and `ℙᵐ` is proper, so the rigidity lemma (`AlbaneseRigidity.lean`) applied to
`(a, x) ↦ g(a·x) · g(x)⁻¹`, which is trivial on the fibre `a = 0` and on the fixed hyperplane
`x₀ = 0`, shows `g(a·x) = g(x)` over an algebraically closed field.  On the chart `D₊(x₀) ≅ 𝔸ᵐ`
this makes `g` constant (`AlbaneseTranslChart.lean`), hence constant everywhere by density
(`AlbaneseNoMapsCore.lean`).  The general case is reduced to the algebraic closure here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

attribute [local instance] MvPolynomial.gradedAlgebra

open Stacks.AlgebraicGeometry.ProjPolyChart in
/-- The core theorem, stated for `projectiveSpaceOver`, over an algebraically closed field. -/
theorem eq_of_projectiveSpace_hom_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    (B : Over (Spec (.of K))) [GrpObj B] [IsSeparated B.hom] [LocallyOfFiniteType B.hom]
    (m : ℕ) (hm : 1 ≤ m) (g : projectiveSpaceOver m (Spec (.of K)) ⟶ B.left)
    (hg : g ≫ B.hom = projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K))
    (x y : projectiveSpaceOver m (Spec (.of K))) : g x = g y := by
  let cmp := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison K m
  have hg0 : (cmp.iso.inv ≫ g) ≫ B.hom = Transl.hX K m := by
    rw [Category.assoc, hg, Iso.inv_comp_eq]
    have h := cmp.toBase
    have hz : (GradedRing.projZeroRingHom' (polyGrading K m)).comp
        (algebraMap K (MvPolynomial (Fin (m + 1)) K)) = algebraMap K (Transl.G K m 0) :=
      Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap (Transl.G K m)
    rw [hz] at h
    exact h.symm
  have := Transl.core_const K m B hm (cmp.iso.inv ≫ g) hg0 (cmp.iso.hom x) (cmp.iso.hom y)
  simpa [Scheme.Hom.comp_apply] using this

end KLOS.AV

end
