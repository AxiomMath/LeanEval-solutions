module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveConnectGeomPoints
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
public import StacksFrontier.AlgebraicGeometry.Curves.ModelNormalization
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.TransitionBase

set_option maxSynthPendingDepth 3

/-!
# A smooth projective curve dominating a curve over an algebraically closed field

Helper for `curveJoined_of_prime`: normalize, then compactify (Stacks 0BXR, 0H1F).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.AV

variable {k : Type u} [Field k]

/-- The normalization of a variety over `k` is a regular curve whose structure map is finite and
surjective over the variety (dimension one). -/
theorem exists_curve_over_curve [IsAlgClosed k] {Γ : Scheme.{u}}
    (s : Γ ⟶ Spec (CommRingCat.of k)) [IsVariety k s] (hdim : topologicalKrullDim Γ = 1)
    (x x' : Spec (CommRingCat.of k) ⟶ Γ) (hx : x ≫ s = 𝟙 _) (hx' : x' ≫ s = 𝟙 _) :
    ∃ (C : Scheme.{u}) (q : C ⟶ Spec (CommRingCat.of k)) (_ : IsCurve k q) (_ : IsProper q)
      (_ : Smooth q) (_ : GeometricallyIrreducible q) (_ : IsProjectiveVariety k q)
      (U : C.Opens) (g : U.toScheme ⟶ Γ),
      g ≫ s = U.ι ≫ q ∧ ∃ c c' : Spec (CommRingCat.of k) ⟶ U.toScheme,
        c ≫ U.ι ≫ q = 𝟙 _ ∧ c' ≫ U.ι ≫ q = 𝟙 _ ∧ c ≫ g = x ∧ c' ≫ g = x' := by
  let N := normalizationSchemeOverField k s
  let ν : N ⟶ Γ := normalizationOverField k s
  have hV : IsVariety k (ν ≫ s) := isVariety_normalizationOverField k s
  have hfin : IsFinite ν := isFinite_normalizationOverField k s
  have hdom : IsDominant ν := isDominant_normalizationOverField k s
  have hsurj : Surjective ν := by
    refine ⟨?_⟩
    have h1 : IsClosed (Set.range ν) := ν.isClosedMap.isClosed_range
    have h2 : Dense (Set.range ν) := IsDominant.denseRange (f := ν)
    rw [← Set.range_eq_univ]
    exact h1.closure_eq ▸ h2.closure_eq
  have hnormal : IsNormal N :=
    Scheme.isNormal_normalizationScheme Γ (finite_irreducibleComponents_of_locallyOfFiniteType k s)
  have hdimN : topologicalKrullDim N = 1 :=
    (topologicalKrullDim_normalizationSchemeOverField k s).trans hdim
  have hcurve : IsCurve k (ν ≫ s) := { topologicalKrullDim_eq_one := hdimN }
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ s)
  have hreg : IsRegular N := isRegular_of_isNormal_of_topologicalKrullDim_le_one N hdimN.le
  obtain ⟨-, Y, q, j, hj, hjq, hcurveY, hproj, hregY, hsm, hfinY, hbdry⟩ :=
    exists_smooth_isProjectiveMorphism_compactification_of_perfectField k (ν ≫ s) hreg
  have hprop : IsProper q := isProper_of_isProjectiveMorphism q hproj
  have hpv : IsProjectiveVariety k q := ⟨hproj⟩
  have : IrreducibleSpace Y := inferInstance
  have hgi : GeometricallyIrreducible q :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k Y q
  obtain ⟨c₀, hc₀, hc₀s⟩ := exists_point_lift_curve s ν x hx
  obtain ⟨c₀', hc₀', hc₀s'⟩ := exists_point_lift_curve s ν x' hx'
  have hιj : j.isoOpensRange.hom ≫ j.opensRange.ι = j := by simp
  refine ⟨Y, q, hcurveY, hprop, hsm, hgi, hpv, j.opensRange, j.isoOpensRange.inv ≫ ν, ?_,
    c₀ ≫ j.isoOpensRange.hom, c₀' ≫ j.isoOpensRange.hom, ?_, ?_, ?_, ?_⟩
  · have h2 : j.opensRange.ι = j.isoOpensRange.inv ≫ j := (Iso.eq_inv_comp _).2 hιj
    rw [h2, Category.assoc, Category.assoc, hjq]
  · simp only [Category.assoc]; rw [← Category.assoc j.isoOpensRange.hom, hιj, hjq]; exact hc₀s
  · simp only [Category.assoc]; rw [← Category.assoc j.isoOpensRange.hom, hιj, hjq]; exact hc₀s'
  · simpa using hc₀
  · simpa using hc₀'

end KLOS.AV

end
