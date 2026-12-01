module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.IrredAssembly.Nodes.CMDim

set_option maxSynthPendingDepth 3

/-!
# Properties of `C_red ⟶ X` for a component `C` of `X_K` (`K/k` algebraic)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Bertini.CM

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {K : Type u} [Field K] [Algebra k K]

/-- `C_red ⟶ X` is an integral morphism when `K/k` is algebraic. -/
instance compToX_isIntegralHom [Algebra.IsAlgebraic k K] (C : Set (XK f K)) (hC : IsClosed C) :
    IsIntegralHom (compToX C hC) := by
  have h1 : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral
  haveI : IsIntegralHom (pX f K) :=
    MorphismProperty.of_isPullback (P := @IsIntegralHom) (IsPullback.of_hasPullback f _).flip h1
  haveI : IsClosedImmersion (compι C hC) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance

/-- A component of `X_K` dominates the integral scheme `X` (flatness of `X_K ⟶ X`): its generic
point maps to the generic point of `X`. -/
theorem compToX_genericPoint [IsIntegral X] (C : Set (XK f K))
    (hC : C ∈ irreducibleComponents (XK f K)) :
    haveI := compSub_isIntegral C hC
    (compToX C (isClosed_of_mem C hC)).base (genericPoint (compSub C (isClosed_of_mem C hC))) =
      genericPoint X := by
  have hCc := isClosed_of_mem C hC
  haveI := compSub_isIntegral C hC
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  haveI : Flat (pX f K) := inferInstance
  set ξ := genericPoint (compSub C hCc)
  set z : XK f K := (compι C hCc).base ξ with hz
  have hηx : genericPoint X ⤳ (pX f K).base z := (genericPoint_specializes _)
  obtain ⟨ξ', hξ'z, hξ'η⟩ := (Flat.generalizingMap (pX f K)) hηx
  have hCrange : Set.range (compι C hCc).base = C := range_compι C hCc
  have hzgen : IsGenericPoint z C := by
    rw [← hCrange]
    have := (genericPoint_spec (compSub C hCc))
    have h2 := this.image (compι C hCc).continuous
    simpa [Set.image_univ, ξ, z] using h2
  have hsub : C ⊆ closure ({ξ'} : Set (XK f K)) := by
    rw [← hzgen.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hξ'z.mem_closure) isClosed_closure
  have hcl : closure ({ξ'} : Set (XK f K)) ⊆ C :=
    hC.2 isIrreducible_singleton.closure hsub
  have : IsGenericPoint ξ' C := Set.Subset.antisymm hcl hsub
  have heq : ξ' = z := this.eq hzgen
  rw [Scheme.Hom.comp_apply, ← hξ'η, heq]

/-- Hence `C_red ⟶ X` is surjective and the dimensions agree. -/
theorem dim_comp_eq [Algebra.IsAlgebraic k K] [IsIntegral X] (C : Set (XK f K))
    (hC : C ∈ irreducibleComponents (XK f K)) :
    topologicalKrullDim (compSub C (isClosed_of_mem C hC)) = topologicalKrullDim X := by
  haveI := compSub_isIntegral C hC
  have hgen := compToX_genericPoint (f := f) (K := K) C hC
  haveI : Surjective (compToX C (isClosed_of_mem C hC)) := by
    constructor
    have hcl : IsClosed (Set.range (compToX C (isClosed_of_mem C hC)).base) :=
      (compToX C (isClosed_of_mem C hC)).isClosedMap.isClosed_range
    have hmem : genericPoint X ∈ Set.range (compToX C (isClosed_of_mem C hC)).base :=
      ⟨_, hgen⟩
    have : closure {genericPoint X} ⊆ Set.range (compToX C (isClosed_of_mem C hC)).base :=
      closure_minimal (Set.singleton_subset_iff.mpr hmem) hcl
    rw [genericPoint_spec X |>.def] at this
    exact Set.range_eq_univ.mp (Set.univ_subset_iff.mp this)
  exact topologicalKrullDim_eq_of_isIntegralHom_of_surjective (compToX C (isClosed_of_mem C hC))

/-- A codimension-one point of a component maps to a point of codimension `≤ 1` of `X`. -/
theorem coheight_compToX_le [Algebra.IsAlgebraic k K] [IsIntegral X] [LocallyOfFiniteType f]
    (C : Set (XK f K)) (hC : C ∈ irreducibleComponents (XK f K))
    (y : compSub C (isClosed_of_mem C hC)) (hy : Order.coheight y = 1) :
    Order.coheight ((compToX C (isClosed_of_mem C hC)).base y) ≤ 1 := by
  haveI := compSub_isIntegral C hC
  haveI : LocallyOfFiniteType (compHom C (isClosed_of_mem C hC)) := by
    unfold compHom; infer_instance
  have hY := dim_closure_add_coheight (compHom C (isClosed_of_mem C hC)) y
  have hX := dim_closure_add_coheight f ((compToX C (isClosed_of_mem C hC)).base y)
  have hle := dim_closure_le_of_isIntegralHom (compToX C (isClosed_of_mem C hC)) y
  have hdim := dim_comp_eq (f := f) (K := K) C hC
  have hfin : topologicalKrullDim X < ⊤ := topologicalKrullDim_lt_top_of_isIntegral k f (𝟙 X)
  have hbot : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨⟨closure {genericPoint X}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg
  rw [hy] at hY
  rw [hdim] at hY
  generalize (Order.coheight ((compToX C (isClosed_of_mem C hC)).base y)) = c at hX ⊢
  generalize topologicalKrullDim (closure {y} : Set (compSub C (isClosed_of_mem C hC))) = b at *
  generalize topologicalKrullDim (closure {(compToX C (isClosed_of_mem C hC)).base y} :
    Set X) = a at *
  generalize topologicalKrullDim X = D at *
  induction D using WithBot.recBotCoe with
  | bot => simp at hbot
  | coe D =>
  induction a using WithBot.recBotCoe with
  | bot => simp_all
  | coe a =>
  induction b using WithBot.recBotCoe with
  | bot => simp_all
  | coe b =>
  norm_cast at hX hY hle hfin
  have hDne : D ≠ ⊤ := by rintro rfl; simp at hfin
  have hane : a ≠ ⊤ := by
    intro h; subst h; simp at hX; exact hDne hX.symm
  lift a to ℕ using hane
  lift D to ℕ using hDne
  have hbne : b ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top a) hle
  have hcne : c ≠ ⊤ := by
    rintro rfl
    simp at hX
  lift b to ℕ using hbne
  lift c to ℕ using hcne
  norm_cast at hle hX hY ⊢
  omega

end KLOS.Bertini.CM

end
