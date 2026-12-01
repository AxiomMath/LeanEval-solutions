module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2Proj
public import StacksFrontier.AlgebraicGeometry.EnriquesSeveriZariski.SectionSelection
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.TwistSectionsAreForms
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistSectionsCoeffAction
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.UniversalFamilyOverProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeAffineBase

set_option maxSynthPendingDepth 3

/-!
# `k`-linearity of the degree-`n` section map on `ℙ^m_k`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

namespace KLOS.Chow.N1.Calc.Emb2

attribute [local instance] MvPolynomial.gradedAlgebra

open Opposite Stacks.AlgebraicGeometry.ProjStalkGlobalSections in
/-- The value at a point of the global function named by a degree-zero element is `z / 1`. -/
theorem degreeZeroRingToGlobalSections_val' (m : ℕ) (k : Type u) [Field k]
    (z : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k 0)
    (x : ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)) :
    HomogeneousLocalization.val
      ((degreeZeroRingToGlobalSections (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) z).1
        ⟨x, trivial⟩) =
      algebraMap _ (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
        (z : MvPolynomial (Fin (m + 1)) k) := by
  rw [← Proj.stalkIso'_germ _ ⊤ x trivial (degreeZeroRingToGlobalSections _ z),
    degreeZeroRingToGlobalSections_stalk]
  change Localization.mk z.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) = _
  exact Localization.mk_algebraMap (A := MvPolynomial (Fin (m + 1)) k) z.1

open Opposite Stacks.AlgebraicGeometry.ProjStalkGlobalSections in
theorem scalar_eq (m : ℕ) (k : Type u) [Field k] (c : k) :
    (projModelToSpec k m).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) =
      degreeZeroRingToGlobalSections (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k)
        ⟨MvPolynomial.C c, Stacks.ProjectiveSpace.Cohomology.C_mem_polyGrading_zero k m c⟩ := by
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  obtain ⟨x, hx⟩ := x
  rw [← Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.projToSpecCoeff_eq_projModelToSpec]
  refine (Stacks.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_appTop_val k m c x).trans ?_
  exact (degreeZeroRingToGlobalSections_val' m k
    ⟨MvPolynomial.C c, Stacks.ProjectiveSpace.Cohomology.C_mem_polyGrading_zero k m c⟩ x).symm

/-- The degree-`n` section map `k[x]_n → Γ(ℙ^m_k, 𝒪(n))` as a `k`-linear map, for the
`k`-structure through the structure morphism `projModelToSpec`. -/
def degLin (m n : ℕ) (k : Type u) [Field k] :
    MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k n →ₗ[k]
      globalSectionsOverField k (projModelToSpec k m)
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ)) where
  toFun a := degreeSection (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n a
  map_add' a b := map_add (degreeSectionHom (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n) a b
  map_smul' c a := by
    have h1 := Stacks.AlgebraicGeometry.ProjectiveSpaceSections.degreeSection_smul_of_coe_eq_mul
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) n
      ⟨MvPolynomial.C c, Stacks.ProjectiveSpace.Cohomology.C_mem_polyGrading_zero k m c⟩ a (c • a)
      (by simp [Algebra.smul_def])
    refine h1.trans ?_
    rw [← scalar_eq]
    rfl

end KLOS.Chow.N1.Calc.Emb2

end
