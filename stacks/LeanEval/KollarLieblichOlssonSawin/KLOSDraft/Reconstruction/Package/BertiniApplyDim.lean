module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApplyRestrict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApplyDimTop

set_option maxSynthPendingDepth 3

/-!
# Dimension of the components of `Z(f) ∩ Z(g)`

If no irreducible component of `Z(f)` lies in `Z(g)` then every irreducible component `T` of
`B = Z(f) ∩ Z(g)` is a proper closed irreducible subset of a component of `Z(f)`, which in turn is a
proper closed irreducible subset of `X` (as `f ≠ 0`); hence `dim T + 2 ≤ dim X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem SheafModel.dim_add_two_le_of_base [CompactSpace X] (Mo : SheafModel S E) {f g : L κ E}
    (hf : f ≠ 0)
    (hcomp : ∀ η : (Mo.Zf f).subscheme, closure {η} ∈ irreducibleComponents (Mo.Zf f).subscheme →
      (Mo.Zf f).subschemeι.base η ∉ (zeroScheme X Mo.M (Mo.e g)).support)
    {Z : Set (Mo.base f g)} (hZ : Z ∈ irreducibleComponents (Mo.base f g)) :
    topologicalKrullDim Z + 2 ≤ topologicalKrullDim X := by
  classical
  set If := Mo.Zf f
  set Ig := zeroScheme X Mo.M (Mo.e g)
  let p : Mo.base f g ⟶ If.subscheme := Limits.pullback.fst _ _
  have hZcl : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  have hZirr : IsIrreducible Z := hZ.1
  set t := hZirr.genericPoint
  have ht : closure {t} = Z := by rw [hZirr.isGenericPoint_genericPoint_closure.def, hZcl.closure_eq]
  set u := p.base t
  have hu : If.subschemeι.base u ∈ Ig.support := by
    rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
    let q : Mo.base f g ⟶ Ig.subscheme := Limits.pullback.snd _ _
    have hc : p ≫ If.subschemeι = q ≫ Ig.subschemeι := Limits.pullback.condition
    refine ⟨q t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hc, Scheme.Hom.comp_apply]
  have hnot : closure {u} ∉ irreducibleComponents If.subscheme := fun h => hcomp u h hu
  obtain ⟨W, hW, huW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_singleton (x := u)).closure
  have hne : closure {u} ≠ W := fun h => hnot (h ▸ hW)
  let ιf := If.subschemeι
  have hιf := ιf.isClosedEmbedding
  let S : TopologicalSpace.IrreducibleCloseds X :=
    ⟨ιf.base '' closure {u}, (isIrreducible_singleton.closure).image _ ιf.continuous.continuousOn,
      hιf.isClosedMap _ isClosed_closure⟩
  let C : TopologicalSpace.IrreducibleCloseds X :=
    ⟨ιf.base '' W, hW.1.image _ ιf.continuous.continuousOn,
      hιf.isClosedMap _ (isClosed_of_mem_irreducibleComponents W hW)⟩
  let D : TopologicalSpace.IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  have hinj := hιf.injective
  have hIg : IsClosedImmersion Ig.subschemeι := inferInstance
  have : IsClosedImmersion p :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (IsPullback.of_hasPullback If.subschemeι Ig.subschemeι).flip hIg
  refine bertiniDim_topologicalKrullDim_add_two_le
    (g := fun z : Z => (p ≫ ιf).base z.1)
    ((p ≫ ιf).isClosedEmbedding.isInducing.comp Topology.IsInducing.subtypeVal) S C D ?_ ?_ ?_
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    refine ⟨p.base z, ?_, rfl⟩
    rw [← ht, ← specializes_iff_mem_closure] at hz
    rw [← specializes_iff_mem_closure]
    exact hz.map p.continuous
  · refine lt_of_le_of_ne (show ιf.base '' closure {u} ⊆ ιf.base '' W from Set.image_mono huW) ?_
    intro h
    exact hne (hinj.image_injective (congrArg (fun T : TopologicalSpace.IrreducibleCloseds X =>
      (T : Set X)) h))
  · refine lt_of_le_of_ne (show (C : Set X) ⊆ Set.univ from Set.subset_univ _) ?_
    intro h
    have hη : genericPoint X ∈ (C : Set X) := by
      rw [congrArg (fun T : TopologicalSpace.IrreducibleCloseds X => (T : Set X)) h]; trivial
    have hη' : genericPoint X ∈ (If.support : Set X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨w, -, hw⟩ := hη
      exact ⟨w, hw⟩
    rw [show If = zeroScheme X Mo.M (Mo.e f) from rfl, Mo.support_eq f hf] at hη'
    simp only [Div.supp, Set.mem_iUnion] at hη'
    obtain ⟨y, -, hy⟩ := hη'
    have hle : genericPoint X ≤ y.1 := (specializes_iff_mem_closure.mpr hy)
    have hmax : IsMax (genericPoint X) := fun z _ =>
      (genericPoint_spec X).specializes (Set.mem_univ z)
    have h0 : Order.coheight y.1 ≤ Order.coheight (genericPoint X) := Order.coheight_anti hle
    rw [Order.coheight_eq_zero.mpr hmax, y.2] at h0
    exact absurd h0 (by norm_num)

end KLOS

end
