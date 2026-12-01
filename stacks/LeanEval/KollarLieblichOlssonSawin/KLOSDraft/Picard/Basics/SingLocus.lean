module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

set_option maxSynthPendingDepth 3

/-!
# The non-regular locus of a normal variety is closed of codimension `≥ 2`

* regular locus open: a scheme locally of finite type over a field is J-2 (Stacks 07R5);
* normal ⇒ regular at points of coheight `≤ 1` (field / DVR).
-/

@[expose] public noncomputable section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace KLOS

/-- A Noetherian local ring which is a field is regular. (Adapted from the private
`isRegularLocalRing_of_isField` of `StacksDraft.AlgebraicGeometry.Curves.MulticrossSingularityCriterion`.) -/
theorem isRegularLocalRing_of_isField_aux (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (h : IsField A) : IsRegularLocalRing A := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp h]
  simpa using ringKrullDim_nonneg_of_nontrivial (R := A)

/-- A point of coheight `≤ 1` of a locally Noetherian normal scheme is regular. -/
theorem isRegPt_of_coheight_le_one {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] {x : X}
    (hx : coheight x ≤ 1) : IsRegPt x := by
  rcases hx.lt_or_eq with h0 | h1
  · have h0' : coheight x = 0 := ENat.lt_one_iff_eq_zero.mp h0
    have hd : ringKrullDim (X.presheaf.stalk x) = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, h0']; rfl
    haveI : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
    haveI : IsDomain (X.presheaf.stalk x) := inferInstance
    exact isRegularLocalRing_of_isField_aux _ Ring.KrullDimLE.isField_of_isReduced
  · haveI := isDiscreteValuationRing_stalk_of_coheight_eq_one h1
    show IsRegularLocalRing (X.presheaf.stalk x)
    infer_instance

theorem exists_singLocus_aux {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
    (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X] :
    ∃ S : Set X, IsCodimTwo S ∧ ∀ x, ¬ IsRegPt x → x ∈ S := by
  have := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hN : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hJ := Scheme.isJ2_of_locallyOfFiniteType_over_field k f
  have hopen : IsOpen (regularLocus X) := hJ.isOpen_regularLocus (𝟙 X)
  refine ⟨singularLocus X, ⟨hopen.isClosed_compl, fun b hb => ?_⟩, fun x hx => hx⟩
  by_contra h
  have h2 : coheight b ≤ 1 := by
    have h2 : coheight b < 1 + 1 := by
      have := not_le.mp h
      rwa [one_add_one_eq_two]
    exact (ENat.lt_add_one_iff (by simp)).mp h2
  exact hb (isRegPt_of_coheight_le_one h2)

end KLOS

end
