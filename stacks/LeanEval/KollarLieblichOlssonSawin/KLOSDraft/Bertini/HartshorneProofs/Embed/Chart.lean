module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.SectionExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection

set_option maxSynthPendingDepth 3

/-!
# The preimage of `D₊(Tᵢ)` under the morphism of a generating family is `X_{sᵢ}`

The first lemma is copied from `AlgebraicGeometry.PlaneConic.preimage_basicOpen_toPolynomialModel`
(StacksDraft, newer than our pin), whose proof is generic.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open Stacks.ProjectiveFromSections Stacks.ProjectiveSpaceChartRatio
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one coeffToAway)

universe u

namespace KLOS.Bertini.Hartshorne.Embed

section Preimage

variable {k : Type u} [Field k] {n : ℕ} {X : Scheme.{u}} {L : X.Modules}
  [Stacks.Ample.IsInvertibleModule X L] (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)
  (f : X ⟶ Spec (CommRingCat.of k))

theorem preimage_basicOpen_toPolynomialModel (i : Fin (n + 1)) :
    toPolynomialModel s hs f ⁻¹ᵁ Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) =
      nvCover s i := by
  have key : ∀ j, toPolynomialModel s hs f ⁻¹ᵁ Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)
      ⊓ nvCover s j = nvCover s i ⊓ nvCover s j := by
    intro j
    have h1 : (nvCover s j).ι ⁻¹ᵁ (toPolynomialModel s hs f ⁻¹ᵁ
        Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)) =
        (nvCover s j).toScheme.basicOpen (chartRatio s j i) := by
      rw [← Scheme.Hom.comp_preimage, ι_toPolynomialModel,
        Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos (X_mem_one k n i),
        MvPolynomial.eval₂Hom_X']
    have h2 := congrArg ((nvCover s j).ι ''ᵁ ·) h1
    simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      chartRatio, Scheme.Opens.ι_image_basicOpen_topIso_inv] at h2
    rw [inf_comm, h2]
    exact (Stacks.SectionExtension.nonvanishingOpen_inf_eq_basicOpen (s j) (s i) le_rfl
      (ratio s j i) (ratio_smul s j i).symm).symm
  have hcov := isOpenCover_nvCover_of_generatesStalks s hs
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (⨆ j, nvCover s j) := by
      rw [show (⨆ j, nvCover s j) = ⊤ from hcov]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    have : x ∈ nvCover s i ⊓ nvCover s j := key j ▸ ⟨hx, hj⟩
    exact this.1
  · intro x hx
    have : x ∈ toPolynomialModel s hs f ⁻¹ᵁ Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)
        ⊓ nvCover s i := (key i).symm ▸ ⟨hx, hx⟩
    exact this.1

end Preimage

end KLOS.Bertini.Hartshorne.Embed

end
