module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

set_option maxSynthPendingDepth 3

/-!
# Finite fibres from finitely many points over an algebraically closed field

If `p : X ⟶ Y` is locally of finite type and `a : Spec Ω ⟶ Y` with `Ω` algebraically closed has
only finitely many lifts to `X`, then the fibre of `p` over the image point of `a` is finite
(closed points of the fibre have finite residue extensions, hence give `Ω`-points; the fibre is
Jacobson).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace KLOS.Descent

theorem fiber_finite_aux {X Y : Scheme.{u}} (p : X ⟶ Y) [LocallyOfFiniteType p] (y : Y)
    (z : p.fiber y) (hz : IsClosed {z}) :
    IsFinite ((p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y) := by
  haveI : JacobsonSpace (p.fiber y) := inferInstance
  haveI : LocallyOfFiniteType ((p.fiber y).fromSpecResidueField z) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hz
  haveI : LocallyOfFiniteType (p.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd p (Y.fromSpecResidueField y)))
  rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
  infer_instance

theorem finite_preimage_of_finite_lifts {X Y : Scheme.{u}} (p : X ⟶ Y) [LocallyOfFiniteType p]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (a : Spec (CommRingCat.of Ω) ⟶ Y)
    (hfin : Finite {s : Spec (CommRingCat.of Ω) ⟶ X // s ≫ p = a}) :
    (p ⁻¹' {a (IsLocalRing.closedPoint Ω)}).Finite := by
  set y := a (IsLocalRing.closedPoint Ω) with hy
  set φ : Y.residueField y ⟶ CommRingCat.of Ω := ((Scheme.SpecToEquivOfField Ω Y) a).snd with hφ
  have ha : a = Spec.map φ ≫ Y.fromSpecResidueField y :=
    ((Scheme.SpecToEquivOfField Ω Y).symm_apply_apply a).symm
  have hcond : p.fiberι y ≫ p = p.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y :=
    pullback.condition
  have hclosed : ∀ z : p.fiber y, IsClosed {z} → ∃ s : {s : Spec (CommRingCat.of Ω) ⟶ X // s ≫ p = a},
      s.1 (IsLocalRing.closedPoint Ω) = p.fiberι y z := by
    intro z hz
    have hf := fiber_finite_aux p y z hz
    set ρ := Spec.preimage ((p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y) with hρ
    have hρf : ρ.hom.Finite := by
      rw [← IsFinite.SpecMap_iff, hρ, Spec.map_preimage]; exact hf
    letI : Algebra (Y.residueField y) ((p.fiber y).residueField z) := ρ.hom.toAlgebra
    letI : Algebra (Y.residueField y) Ω := φ.hom.toAlgebra
    haveI : Module.Finite (Y.residueField y) ((p.fiber y).residueField z) := hρf
    haveI : Algebra.IsAlgebraic (Y.residueField y) ((p.fiber y).residueField z) := inferInstance
    obtain ⟨χ⟩ : Nonempty (((p.fiber y).residueField z) →ₐ[Y.residueField y] Ω) :=
      ⟨IsAlgClosed.lift⟩
    refine ⟨⟨Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (p.fiber y).fromSpecResidueField z ≫ p.fiberι y, ?_⟩, ?_⟩
    · have h1 : (p.fiber y).fromSpecResidueField z ≫ p.fiberToSpecResidueField y = Spec.map ρ := by
        rw [hρ, Spec.map_preimage]
      have h2 : ρ ≫ CommRingCat.ofHom χ.toRingHom = φ := by
        ext c
        exact χ.commutes c
      calc _ = Spec.map (CommRingCat.ofHom χ.toRingHom) ≫ (p.fiber y).fromSpecResidueField z ≫
            p.fiberToSpecResidueField y ≫ Y.fromSpecResidueField y := by
              rw [Category.assoc, Category.assoc, hcond]
        _ = a := by
              rw [← Category.assoc ((p.fiber y).fromSpecResidueField z), h1, ← Category.assoc, ← Spec.map_comp]
              exact (congrArg (fun m => Spec.map m ≫ Y.fromSpecResidueField y) h2).trans ha.symm
    · show (p.fiberι y) (((p.fiber y).fromSpecResidueField z) (Spec.map (CommRingCat.ofHom χ.toRingHom) (IsLocalRing.closedPoint Ω))) = _
      rw [Scheme.fromSpecResidueField_apply]
  -- closed points of the fibre are finite
  have hfinF : Finite (p.fiber y) := by
    classical
    have hinj : Function.Injective (fun z : {z : p.fiber y // IsClosed {z}} => (hclosed z.1 z.2).choose) := by
      intro z z' h
      apply Subtype.ext
      have h1 := (hclosed z.1 z.2).choose_spec
      have h2 := (hclosed z'.1 z'.2).choose_spec
      have : (p.fiberι y) z.1 = (p.fiberι y) z'.1 := by
        rw [← h1, ← h2]
        exact congrArg (fun s : {s : Spec (CommRingCat.of Ω) ⟶ X // s ≫ p = a} => s.1 (IsLocalRing.closedPoint Ω)) h
      exact ((p.fiberι y).isEmbedding.injective this)
    haveI : Finite {z : p.fiber y // IsClosed {z}} := Finite.of_injective _ hinj
    have hS : (closedPoints (p.fiber y)).Finite :=
      Set.finite_coe_iff.mp (inferInstanceAs (Finite {z : p.fiber y // IsClosed {z}}))
    have hcl : IsClosed (closedPoints (p.fiber y)) := by
      rw [← Set.biUnion_of_singleton (closedPoints (p.fiber y))]
      exact hS.isClosed_biUnion fun z hz => hz
    have := JacobsonSpace.closure_inter_closedPoints (X := p.fiber y) (Z := Set.univ) isClosed_univ
    rw [Set.univ_inter, hcl.closure_eq] at this
    rw [← Set.finite_univ_iff, ← this]
    exact hS
  have e := p.fiberHomeo y
  haveI : Finite (p ⁻¹' {y}) := Finite.of_equiv _ e.toEquiv
  exact Set.toFinite _
end KLOS.Descent

end
