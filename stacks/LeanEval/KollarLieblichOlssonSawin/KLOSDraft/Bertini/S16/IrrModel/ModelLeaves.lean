module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ReducedDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Inst
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.IrrModel.Helpers
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Morphism
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Canonical
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Substitution
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OtherRoot
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine

set_option maxSynthPendingDepth 3

/-!
# Leaves for the projective model of an immersion (Bertini 10.1.16(1))

Notation: `P = ℙᴺ_k`, `π : P ⟶ Spec k`, `𝒪(1)` its hyperplane sheaf, `xᵢ = π_ℤ^* Tᵢ` the coordinate
sections.  For a closed integral subscheme `i : Y ⟶ P` the model is `(Y, i^*𝒪(1), span(i^* xᵢ))`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion Stacks.TwistPullbackPinned
  KLOS.Bertini

universe u

namespace KLOS.Bertini.S16.IrrModel

variable (k : Type u) [Field k] (N : ℕ)

/-- Projective space `ℙᴺ_k`. -/
abbrev PN : Scheme.{u} := projectiveSpaceOver N (Spec (.of k))

/-- The structure morphism `ℙᴺ_k ⟶ Spec k`. -/
abbrev PNhom : PN k N ⟶ Spec (.of k) := Stacks.Tag01VT.projectiveSpaceHom N (Spec (.of k))

/-- The hyperplane sheaf `𝒪(1)` on `ℙᴺ_k`. -/
abbrev O1 : (PN k N).Modules := projectiveSpaceTwistingSheaf N (Spec (.of k))

/-- The coordinate sections of `𝒪(1)`. -/
def coordSec (i : Fin (N + 1)) : Γ(O1 k N, ⊤) :=
  pullbackGlobalSections (projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)))
    (twistingSheafAtUniverse.{u} N) (coordGlobalSection.{u} N i)

variable {k N}

/-- **Leaf L1.** The scheme-theoretic image of a quasi-compact immersion from an integral scheme is
integral (reduced since `T` is, irreducible since `T ⟶ image` is dominant). -/
theorem isIntegral_image {T P : Scheme.{u}} (h : T ⟶ P) [IsIntegral T] [IsImmersion h]
    [QuasiCompact h] : IsIntegral h.image := by
  have : IrreducibleSpace h.image := by
    refine (irreducibleSpace_def _).mpr ?_
    rw [Set.top_eq_univ, ← h.toImage.denseRange.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ T).image _
      h.toImage.continuous.continuousOn).closure
  haveI : IsReduced h.image := inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- **Leaf L2.** The restriction of `𝒪(1)` to a closed subscheme of `ℙᴺ_k` is invertible. -/
theorem isInvertible_pullback_O1 {Y : Scheme.{u}} (i : Y ⟶ PN k N) :
    IsInvertibleModule Y ((Scheme.Modules.pullback i).obj (O1 k N)) :=
  Stacks.InvertiblePullback.isInvertibleModule_pullback i (O1 k N)

/-- **Leaf L3.** The restriction of `𝒪(1)` to a closed subscheme of `ℙᴺ_k` is ample. -/
theorem isAmple_pullback_O1 {Y : Scheme.{u}} (i : Y ⟶ PN k N) [IsClosedImmersion i] :
    letI := isInvertible_pullback_O1 i
    Scheme.Modules.IsAmple Y ((Scheme.Modules.pullback i).obj (O1 k N)) :=
  Scheme.Modules.isAmple_pullback_of_isClosedImmersion i (O1 k N)
    ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).1
      (Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf N (Spec (.of k))))

/-- **Leaf L4.** The coordinate sections of `𝒪(1)` have no common zero. -/
theorem exists_coordSec_notMem_zeroLocus (x : PN k N) :
    ∃ i, x ∉ zeroLocus (O1 k N) (coordSec k N i) := by
  obtain ⟨i, hi⟩ := Stacks.ProjectiveSpaceModuli.exists_mem_nonvanishingLocus_coordGlobalSection
    ((projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k))).base x)
  refine ⟨i, ?_⟩
  have h := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections
    (projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k))) (twistingSheafAtUniverse.{u} N)
    (coordGlobalSection.{u} N i)
  have h2 : x ∈ nonvanishingLocus (O1 k N) (coordSec k N i) :=
    (Set.ext_iff.1 h x).1 hi
  exact (notMem_zeroLocus_iff' _ _).2 h2

/-- **Leaf L5.** Hyperplane sections of `T` are pull-backs of hyperplane sections of `Y`: if
`ι ≫ i = ν_{(c)}` then `Z(Σ aᵢ cᵢ) = ι⁻¹ Z(Σ aᵢ i^* xᵢ)`. -/
theorem zeroLocus_hyperplaneSection_eq {T Y : Scheme.{u}} (g : T ⟶ Spec (.of k))
    {M : T.Modules} [IsInvertibleModule T M] (c : Fin (N + 1) → Γ(M, ⊤)) (hc : GeneratesStalks c)
    (i : Y ⟶ PN k N) (ι : T ⟶ Y) (hι : ι ≫ i = toProjectiveSpaceOver c hc g)
    (a : Fin (N + 1) → k) :
    letI := isInvertible_pullback_O1 i
    zeroLocus M (KLOS.hyperplaneSection g c a) =
      ι.base ⁻¹' zeroLocus ((Scheme.Modules.pullback i).obj (O1 k N))
        (KLOS.hyperplaneSection (i ≫ PNhom k N)
          (fun j => pullbackGlobalSections i (O1 k N) (coordSec k N j)) a) := by
  letI := isInvertible_pullback_O1 i
  haveI : IsInvertibleModule T ((Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback i).obj (O1 k N))) :=
    Stacks.InvertiblePullback.isInvertibleModule_pullback ι _
  obtain ⟨θ, hθ⟩ := exists_iso_projectiveSpaceTwistingSheaf_toProjectiveSpaceOver c hc g
  set e : (Scheme.Modules.pullback ι).obj ((Scheme.Modules.pullback i).obj (O1 k N)) ≅ M :=
    (Scheme.Modules.pullbackComp ι i).app (O1 k N) ≪≫ (Scheme.Modules.pullbackCongr hι).app (O1 k N)
      ≪≫ θ with he
  have hg : g = ι ≫ (i ≫ PNhom k N) := by
    rw [← Category.assoc, hι, toProjectiveSpaceOver_fst]
  have hj : ∀ j, e.hom.app ⊤ (pullbackGlobalSections ι ((Scheme.Modules.pullback i).obj (O1 k N))
      (pullbackGlobalSections i (O1 k N) (coordSec k N j))) = c j := by
    intro j
    have h1 := AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp ι i (O1 k N)
      (coordSec k N j)
    have h2 := pullbackSectionTop_congr hι (O1 k N) (coordSec k N j)
    have h3 := hθ j
    have h4 : coordSec k N j = pullbackSectionTop
        (projectiveSpaceOver.toIntegralAtUniverse N (Spec (.of k)))
        (twistingSheafAtUniverse.{u} N) (coordGlobalSection.{u} N j) :=
      pullbackGlobalSections_eq_pullbackSectionTop _ _ _
    have hstep : ∀ y, e.hom.app ⊤ y = θ.hom.app ⊤ (((Scheme.Modules.pullbackCongr hι).hom.app
        (O1 k N)).app ⊤ (((Scheme.Modules.pullbackComp ι i).hom.app (O1 k N)).app ⊤ y)) := by
      intro y
      simp only [he, Iso.trans_hom, Scheme.Modules.Hom.comp_app]
      rfl
    rw [hstep, h1, pullbackGlobalSections_eq_pullbackSectionTop (ι ≫ i)]
    erw [h2]
    rw [h4]
    exact h3
  have key : e.hom.app ⊤ (pullbackGlobalSections ι ((Scheme.Modules.pullback i).obj (O1 k N))
      (KLOS.hyperplaneSection (i ≫ PNhom k N)
          (fun j => pullbackGlobalSections i (O1 k N) (coordSec k N j)) a)) =
      KLOS.hyperplaneSection g c a := by
    unfold KLOS.hyperplaneSection
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul,
      Scheme.Modules.Hom.app_smul, hj j]
    have h1 := RingHom.congr_fun
      (Stacks.ProjectiveSpaceChartRatio.baseRingHom_comp ι (i ≫ PNhom k N)) (a j)
    simp only [RingHom.comp_apply] at h1
    rw [hg]
    exact congrArg (· • c j) h1
  ext x
  rw [← not_iff_not, Set.mem_preimage, notMem_zeroLocus_iff', notMem_zeroLocus_iff', ← key,
    Stacks.Ample.nonvanishingLocus_congr e, ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  rfl

end KLOS.Bertini.S16.IrrModel

end
