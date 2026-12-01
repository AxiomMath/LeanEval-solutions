module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Koszul
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import StacksFrontier.AlgebraicGeometry.Intersection.MovingLemma.KeyLemma

set_option maxSynthPendingDepth 3

/-!
# Dimension estimates for base loci of good pairs

Dimension-theoretic input for the Bertini-type step of the reconstruction: for a projective
`κ`-variety `X`, closures of codimension-one points have dimension `dim X - 1`, and a closed
irreducible subset of the base locus of a good pair of sections `(f, g)` has codimension at least
two, via the Koszul-type description of the base scheme.

## Main results
* `KLOS.dim_closure_codimOne_aux` : `dim closure {Z} + 1 = dim X` for a codimension-one point `Z`.
* `KLOS.SheafModel.IsGoodPair.dim_le_aux` : a closed irreducible `T` in the base locus of a good pair
  satisfies `dim T + 2 ≤ dim X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- N1: the closure of a codimension-one point has dimension `dim X - 1`. -/
theorem dim_closure_codimOne_aux (S : KStr X κ) (Z : CodimOne X) :
    topologicalKrullDim (closure {Z.1} : Set X) + 1 = topologicalKrullDim X := by
  haveI : LocallyOfFiniteType S.g := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  have hform := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk κ X S.g Z.1
  have hat := topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional κ X S.g
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace X) Z.1
  have hcl := topologicalKrullDim_closure_singleton_eq_trdeg κ X S.g Z.1
  have hst : ringKrullDim (X.presheaf.stalk Z.1) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, Z.2]; rfl
  rw [hcl, ← hat, hform, hst]

/-- N2/N3: a closed irreducible subset of the base locus of a good pair has codimension `≥ 2`. -/
theorem SheafModel.IsGoodPair.dim_le_aux (Mo : SheafModel S E) {f g : L κ E}
    (h : Mo.IsGoodPair f g) {T : Set X} (hT : IsClosed T) (hirr : IsIrreducible T)
    (hsub : T ⊆ Mo.baseSupport f g) :
    topologicalKrullDim T + 2 ≤ topologicalKrullDim X := by
  let If := zeroScheme X Mo.M (Mo.e f)
  let Ig := zeroScheme X Mo.M (Mo.e g)
  let hB : Limits.pullback If.subschemeι Ig.subschemeι ⟶ X :=
    Limits.pullback.fst If.subschemeι Ig.subschemeι ≫ If.subschemeι
  haveI : IsClosedImmersion hB := inferInstance
  have hemb : Topology.IsClosedEmbedding hB := hB.isClosedEmbedding
  have hrange : Set.range hB = Mo.baseSupport f g := by
    show Set.range (If.subschemeι ∘ Limits.pullback.fst If.subschemeι Ig.subschemeι) = _
    rw [Set.range_comp, Scheme.Pullback.range_fst]
    rw [Set.image_preimage_eq_inter_range, Scheme.IdealSheafData.range_subschemeι,
      Scheme.IdealSheafData.range_subschemeι]
    exact Set.inter_comm _ _
  obtain ⟨t, ht⟩ := QuasiSober.sober hirr hT
  have htT : t ∈ T := ht.mem
  obtain ⟨b, hb⟩ : t ∈ Set.range hB := hrange ▸ hsub htT
  have hC : IsIrreducible (closure {b} : Set (Mo.base f g)) := isIrreducible_singleton.closure
  obtain ⟨Z, hZ, hCZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hC
  have himg : hB '' closure {b} = T := by
    rw [← hemb.closure_image_eq, Set.image_singleton, hb]
    exact ht.def
  have h1 : topologicalKrullDim T ≤ topologicalKrullDim (hB '' Z) := by
    rw [← himg]
    exact topologicalKrullDim_le_of_subset (Set.image_mono hCZ)
  have h2 : topologicalKrullDim (hB '' Z) = topologicalKrullDim Z :=
    topologicalKrullDim_image_eq_of_isEmbedding hemb.isEmbedding Z
  have h3 := h.2.2 Z hZ
  calc topologicalKrullDim T + 2 ≤ topologicalKrullDim Z + 2 := by
        rw [h2] at h1; gcongr
    _ = topologicalKrullDim X := h3

end KLOS

end
