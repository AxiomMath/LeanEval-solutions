module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Local

set_option maxSynthPendingDepth 3

/-!
# Charts: local properties of closed subschemes via affine charts (for `Prop/Main.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The chart ring `Γ(X, W) ⧸ I(W)` of a closed subscheme is of finite type over `k` when the
closed subscheme is locally of finite type over `k`. -/
theorem finiteType_chart [LocallyOfFiniteType f] (I : X.IdealSheafData) (W : X.affineOpens) :
    letI : Algebra k Γ(X, W.1) := (algW f W).toAlgebra
    Algebra.FiniteType k (Γ(X, W.1) ⧸ I.ideal W) := by
  have h1 : RingHom.FiniteType (f.appLE ⊤ W.1 le_top).hom :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨⊤, isAffineOpen_top _⟩ W le_top
  have h2 : RingHom.FiniteType (chartMap f I W) :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) h1
  have h3 : RingHom.FiniteType (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.toRingHom :=
    RingHom.FiniteType.of_surjective _ (RingEquiv.surjective _)
  have h4 := RingHom.FiniteType.comp h2 h3
  rw [← algebraMap_quotient_eq f I W] at h4
  exact h4

variable {f}

/-- The open subscheme `ι⁻¹ W` of a closed subscheme is `Spec` of the chart ring. -/
def chartIso (I : X.IdealSheafData) (W : X.affineOpens) :
    (I.subschemeι ⁻¹ᵁ W.1).toScheme ≅ Spec (CommRingCat.of (Γ(X, W.1) ⧸ I.ideal W)) :=
  (W.2.preimage I.subschemeι).isoSpec ≪≫ Scheme.Spec.mapIso (I.subschemeObjIso W).symm.op

/-- A local property of schemes holds for the chart ring of a closed subscheme having it. -/
theorem ringProp_chart {P : Scheme.{u} → Prop} (hP : LocalSchemeProp P) (I : X.IdealSheafData)
    (hI : P I.subscheme) (W : X.affineOpens) : RingProp P (Γ(X, W.1) ⧸ I.ideal W) :=
  hP.iso (chartIso I W) (hP.open_ hI _)

/-- A closed subscheme has a local property if it is so on charts covering it. -/
theorem prop_of_charts {P : Scheme.{u} → Prop} (hP : LocalSchemeProp P) (I : X.IdealSheafData)
    (h : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ RingProp P (Γ(X, W.1) ⧸ I.ideal W)) :
    P I.subscheme := by
  refine hP.cover fun y => ?_
  obtain ⟨W, hyW, hW⟩ := h (I.subschemeι y)
  exact ⟨I.subschemeι ⁻¹ᵁ W.1, hyW, hP.iso (chartIso I W).symm hW⟩

end KLOS.Bertini.SmoothCI

end
