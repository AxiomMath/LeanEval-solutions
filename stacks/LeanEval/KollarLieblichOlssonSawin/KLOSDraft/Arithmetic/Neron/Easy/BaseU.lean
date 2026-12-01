module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import StacksFrontier.AlgebraicGeometry.AmpleDimensionOne.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.PicardQuotient
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

set_option maxSynthPendingDepth 3

/-!
# Facts about the base `U ⊆ ℙ¹_k` (helpers for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem Setting.topologicalKrullDim_U_le (h : Setting k U T j π) : topologicalKrullDim U ≤ 1 := by
  haveI := h.isOpenImmersion
  have h1 := j.isEmbedding.isInducing.topologicalKrullDim_le
  have h2 : topologicalKrullDim (P1 k) = 1 := by
    have := Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 2) (by norm_num)
    simpa using this
  exact h1.trans h2.le

theorem Setting.isClosed_singleton_U (h : Setting k U T j π) [IsIntegral U] {u : U}
    (hu : u ≠ genericPoint U) : IsClosed ({u} : Set U) :=
  AlgebraicGeometry.PlaneConic.isClosed_singleton_of_ne_genericPoint h.topologicalKrullDim_U_le hu

theorem Setting.coheight_U_eq_one (h : Setting k U T j π) [IsIntegral U] {u : U}
    (hu : u ≠ genericPoint U) : Order.coheight u = 1 := by
  have hup : (Order.coheight u : WithBot ℕ∞) ≤ 1 :=
    calc (Order.coheight u : WithBot ℕ∞) ≤ Order.krullDim U := by
          letI := specializationOrder U
          exact Order.coheight_le_krullDim u
      _ = topologicalKrullDim U :=
          Stacks.AlgebraicGeometry.AmpleDimensionOne.krullDim_eq_topologicalKrullDim U
      _ ≤ 1 := h.topologicalKrullDim_U_le
  have hlow : (1 : ℕ∞) ≤ Order.coheight u := by
    letI := specializationOrder U
    simpa [show genericPoint U = (⊤ : U) from rfl, Order.coheight_top] using
      Order.coheight_add_one_le (lt_of_le_of_ne le_top hu)
  exact le_antisymm (by exact_mod_cast hup) hlow

instance isLocallyNoetherian_P1 : IsLocallyNoetherian (P1 k) :=
  Stacks.ProjectiveLine.isLocallyNoetherian_proj k

instance compactSpace_P1 : CompactSpace (P1 k) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.compactSpace_proj k 1

theorem Setting.noetherianSpace_U (h : Setting k U T j π) :
    TopologicalSpace.NoetherianSpace U := by
  haveI := h.isOpenImmersion
  haveI : TopologicalSpace.NoetherianSpace (P1 k) := IsNoetherian.noetherianSpace
  exact j.isEmbedding.isInducing.noetherianSpace

theorem Setting.isLocallyNoetherian_U (h : Setting k U T j π) : IsLocallyNoetherian U := by
  haveI := h.isOpenImmersion
  haveI : LocallyOfFiniteType (j ≫ P1.toSpec k) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (j ≫ P1.toSpec k)

theorem Setting.uniqueFactorizationMonoid_stalk_U (h : Setting k U T j π) (u : U) :
    UniqueFactorizationMonoid (U.presheaf.stalk u) := by
  haveI := h.isOpenImmersion
  haveI : IsIso (j.stalkMap u) := inferInstance
  have := Stacks.ProjectiveLine.uniqueFactorizationMonoid_stalk (k := k) (j.base u)
  exact MulEquiv.uniqueFactorizationMonoid
    (asIso (j.stalkMap u)).commRingCatIsoToRingEquiv.toMulEquiv this

theorem Setting.compactSpace_T (h : Setting k U T j π) : CompactSpace T := by
  haveI := h.noetherianSpace_U
  haveI := isProper_of_isProjectiveMorphism π h.projective
  exact QuasiCompact.compactSpace_of_compactSpace π

theorem Setting.isIrreducible_fibre (h : Setting k U T j π) (u : U) :
    IsIrreducible (π.base ⁻¹' {u}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π u) := h.connected (U.residueField u) _
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π (U.fromSpecResidueField u)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI hsm : Smooth (pullback.snd π (U.fromSpecResidueField u)) :=
    SmoothOfRelativeDimension.smooth 1 _
  haveI : IsIntegral (Scheme.Hom.fiber π u) :=
    @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.residueField u) _ _
      (pullback.snd π (U.fromSpecResidueField u)) hsm hc
  haveI : IrreducibleSpace (Scheme.Hom.fiber π u) := inferInstance
  haveI : IrreducibleSpace (π.base ⁻¹' {u}) :=
    Function.Surjective.irreducibleSpace (Scheme.Hom.fiberHomeo π u).continuous
      (Scheme.Hom.fiberHomeo π u).surjective
  exact isIrreducible_iff_irreducibleSpace.mpr inferInstance

end KLOS.Neron

end
