module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.LocallyFinite
import Mathlib
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactPoincareGeometry
open HyperbolicQuotient Filter
open scoped Pointwise Topology MatrixGroups

/-- The integer modular action inherits actual proper discontinuity from its real image. -/
instance properSL2 : ProperlyDiscontinuousSMul SL2 UpperHalfPlane where
  finite_disjoint_inter_image hK hL := by
    let f := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).rangeRestrict
    have hf : Function.Injective f := by
      intro g h he
      exact Matrix.SpecialLinearGroup.isClosedEmbedding_mapGLInt.injective (congrArg Subtype.val he)
    have hfin := finite_disjoint_inter_image
      (Γ := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range) hK hL
    exact hfin.preimage (f := f) hf.injOn

/-- Passing to the effective image removes the center without adding duplicate terms. -/
instance properEffective : ProperlyDiscontinuousSMul EffectiveModular UpperHalfPlane where
  finite_disjoint_inter_image hK hL := by
    apply ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL2) hK hL).image effectiveProjection).subset
    intro g hg
    obtain ⟨a, rfl⟩ := effectiveProjection_surjective g
    exact ⟨a, hg, rfl⟩

/-- Compact targets have locally finite inverse translates under the actual modular action. -/
theorem locallyFinite_preimage_compact {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    [ProperlyDiscontinuousSMul G UpperHalfPlane] {K : Set UpperHalfPlane} (hK : IsCompact K) :
    LocallyFinite (fun g : G => (fun z => g • z) ⁻¹' K) := by
  intro z
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds z
  refine ⟨V, hV, (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hVc hK).subset ?_⟩
  rintro g ⟨w, hwK, hwV⟩
  exact ⟨g • w, ⟨w, hwV, rfl⟩, hwK⟩

/-- In particular no translation or central multiplicity is suppressed by an assumption. -/
theorem gamma0_locallyFinite {q : ℕ} {K : Set UpperHalfPlane} (hK : IsCompact K) :
    LocallyFinite (fun g : effectiveGamma0 q => (fun z => g • z) ⁻¹' K) :=
  locallyFinite_preimage_compact hK

end DirichletWeylBound.CompactPoincareGeometry
