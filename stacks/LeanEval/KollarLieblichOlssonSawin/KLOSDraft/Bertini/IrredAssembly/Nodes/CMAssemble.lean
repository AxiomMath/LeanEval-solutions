module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMMain

set_option maxSynthPendingDepth 3

/-!
# The component model: statement and assembly
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Bertini.CM

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem exists_component_model_aux [CharZero k] [IsIntegral X] [IsProper f]
    (V : LinSys f L) [FiniteDimensional k V] (hV : IsMobile V) (hdim : ImageDimGE 2 V)
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosure k K]
    (C : Set (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme))
    (hC : C ∈ irreducibleComponents
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme)) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of K)) (_ : IsIntegral Y) (_ : IsProper g)
      (ι : Y ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (_ : IsClosedImmersion ι) (L' : Y.Modules) (_ : IsInvertibleModule Y L')
      (W : LinSys g L') (_ : FiniteDimensional K W) (c : V → W),
      Set.range ι.base = C ∧ IsMobile W ∧ ImageDimGE 2 W ∧
        (∀ v w, c (v + w) = c v + c w) ∧ (∀ (a : k) v, c (a • v) = algebraMap k K a • c v) ∧
        Submodule.span K (Set.range c) = ⊤ ∧
        (∀ s : V, ι.base '' locus (c s) =
          C ∩ (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base ⁻¹' locus s) := by
  classical
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : Algebra.IsAlgebraic k K := IsAlgClosure.isAlgebraic
  have hCc : IsClosed C := isClosed_of_mem C hC
  haveI := compSub_isIntegral C hC
  haveI : FiniteDimensional K (Stacks.Bertini.globalSections K (compHom C hCc) (compModule C hCc L)) :=
    finiteDimensional_comp_sections C hCc
  obtain ⟨t, htV, htη, -⟩ := id hdim
  have hη : ∃ t ∈ V, genericPoint X ∉ zeroLocus L (t : Γ(L, ⊤)) := ⟨t, htV, htη⟩
  refine ⟨compSub C hCc, compHom C hCc, inferInstance, inferInstance, compι C hCc, inferInstance,
    compModule C hCc L, inferInstance, cW C hCc V, inferInstance, cOf C hCc V,
    range_compι C hCc, cW_isMobile C hC V hV hη, ?_, ?_, ?_, ?_, ?_⟩
  · exact cW_imageDimGE C hC V hdim
  · intro v w
    exact Subtype.ext (cmap_add C hCc _ _)
  · intro a v
    exact Subtype.ext (cmap_smul C hCc a _)
  · rw [Submodule.eq_top_iff']
    intro x
    obtain ⟨x, hx⟩ := x
    refine Submodule.span_induction (p := fun x hx => (⟨x, hx⟩ : cW C hCc V) ∈
      Submodule.span K (Set.range (cOf C hCc V))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s, rfl⟩
      exact Submodule.subset_span ⟨s, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y hx hy hxm hym
      exact Submodule.add_mem _ hxm hym
    · intro a x hx hxm
      exact Submodule.smul_mem _ a hxm
  · intro s
    show (compι C hCc).base '' zeroLocus (compModule C hCc L)
      (cmap C hCc L (s : Stacks.Bertini.globalSections k f L) : Γ(compModule C hCc L, ⊤)) = _
    rw [zeroLocus_cmap]
    have h1 : (compToX C hCc).base ⁻¹' zeroLocus L ((s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤)) =
        (compι C hCc).base ⁻¹' ((pX f K).base ⁻¹' zeroLocus L
          ((s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤))) := rfl
    rw [h1, Set.image_preimage_eq_inter_range, range_compι, Set.inter_comm]
    rfl

end KLOS.Bertini.CM

end
