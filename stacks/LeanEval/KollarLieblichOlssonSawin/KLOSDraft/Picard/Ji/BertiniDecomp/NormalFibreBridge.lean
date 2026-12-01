module

public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.NormalTFAE
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso

set_option maxSynthPendingDepth 3

/-!
# Normality of a `k`-point fibre vs geometric normality of the fibre (`k = k̄`)

Over an algebraically closed field, a scheme is geometrically normal iff it is normal, and the
fibre of a morphism at the image of a `k`-point is the pullback along that point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Ji.NormalFibre

variable {k : Type u} [Field k]

/-- For a field `K`, the canonical morphism from the spectrum of the residue field at any point
of `Spec K` to `Spec K` is an isomorphism.  (Proof copied from
`AlgebraicGeometry.isIso_fromSpecResidueField_of_field` in `StacksDraft`, whose import closure
clashes with this file's.) -/
theorem isIso_fromSpecResidueField_of_field' (K : Type u) [Field K]
    (x : Spec (CommRingCat.of K)) :
    IsIso ((Spec (CommRingCat.of K)).fromSpecResidueField x) := by
  obtain rfl : x = (𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base
      (IsLocalRing.closedPoint K) := Subsingleton.elim _ _
  set h := (Spec (CommRingCat.of K)).descResidueField
    (Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of K))))
  have key : Spec.map h ≫ (Spec (CommRingCat.of K)).fromSpecResidueField _ = 𝟙 _ :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K
      (Spec (CommRingCat.of K)) (𝟙 _)
  set ι := (Spec (CommRingCat.of K)).fromSpecResidueField
    ((𝟙 (Spec (CommRingCat.of K)) : _ ⟶ _).base (IsLocalRing.closedPoint K))
  set ψ := Spec.preimage ι
  have key3 : ψ ≫ h = 𝟙 _ :=
    Spec.map_inj.mp (by rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]; exact key)
  have hcomp : ∀ a : K, h.hom (ψ.hom a) = a := fun a =>
    congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f.hom a) key3
  have hIso : IsIso h := (ConcreteCategory.isIso_iff_bijective h).mpr
    ⟨h.hom.injective, fun a => ⟨ψ.hom a, hcomp a⟩⟩
  have : IsIso (Spec.map h) := inferInstance
  have : IsIso (Spec.map h ≫ ι) := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (Spec.map h) ι

theorem isNormal_iff_of_iso {A B : Scheme.{u}} (e : A ≅ B) : IsNormal A ↔ IsNormal B :=
  ⟨fun h => haveI := h; isNormal_of_iso e.symm, fun h => haveI := h; isNormal_of_iso e⟩

theorem isNormal_pullback_iff_of_bijective {Z : Scheme.{u}} (q : Z ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] (hK : Function.Bijective (algebraMap k K)) :
    IsNormal (pullback q (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔ IsNormal Z := by
  haveI : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hK
  haveI : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) := inferInstance
  let e : pullback q (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅ Z :=
    asIso (pullback.fst q _)
  exact isNormal_iff_of_iso e

/-- Over an algebraically closed field, geometric normality is normality. -/
theorem isGeometricallyNormal_iff_isNormal [IsAlgClosed k] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (.of k)) : IsGeometricallyNormal q ↔ IsNormal Z := by
  have T := geometricallyNormal_tfae k Z q
  dsimp only at T
  constructor
  · intro h
    have h12 : IsGeometricallyNormal q ↔ ∀ (k' : Type u) [Field k'] [Algebra k k'],
        IsNormal (pullback q (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := T.out 1 2
    have h2 := h12.1 h k
    exact (isNormal_pullback_iff_of_bijective q k
      (by rw [Algebra.algebraMap_self]; exact Function.bijective_id)).1 h2
  · intro h
    have h16 : IsGeometricallyNormal q ↔ IsNormal (pullback q (Spec.map
        (CommRingCat.ofHom (algebraMap k (perfectClosure k (AlgebraicClosure k)))))) := T.out 1 6
    refine h16.2 ((isNormal_pullback_iff_of_bijective q _ ?_).2 h)
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)
      (K := perfectClosure k (AlgebraicClosure k))

/-- The residue field of a point of `Spec k` is isomorphic to `k`. -/
theorem bijective_residue_spec (p0 : Spec (.of k)) :
    ∃ ψ : CommRingCat.of k ⟶ (Spec (.of k)).residueField p0,
      Function.Bijective ψ.hom := by
  haveI := isIso_fromSpecResidueField_of_field' k p0
  refine ⟨Spec.preimage ((Spec (.of k)).fromSpecResidueField p0), ?_⟩
  rw [← isIso_SpecMap_iff, Spec.map_preimage]
  exact this

theorem isAlgClosed_residueField [IsAlgClosed k] {Y : Scheme.{u}} (g : Spec (.of k) ⟶ Y)
    (p0 : Spec (.of k)) [IsIso (g.residueFieldMap p0)] : IsAlgClosed (Y.residueField (g p0)) := by
  obtain ⟨ψ, hψ⟩ := bijective_residue_spec p0
  have h1 : Function.Bijective (g.residueFieldMap p0).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  have e1 := RingEquiv.ofBijective _ hψ
  have e2 := RingEquiv.ofBijective _ h1
  exact IsAlgClosed.of_ringEquiv k _ (e1.trans e2.symm)

/-- If `g : Spec k ⟶ Y` is a section of `π : Y ⟶ Spec k` then `g` induces an isomorphism of residue
fields at any point. -/
theorem isIso_residueFieldMap_of_section {Y : Scheme.{u}} (π : Y ⟶ Spec (.of k))
    (g : Spec (.of k) ⟶ Y) (hg : g ≫ π = 𝟙 _) (p0 : Spec (.of k)) :
    IsIso (g.residueFieldMap p0) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(g.residueFieldMap p0).hom.injective, fun b => ?_⟩
  have key := Scheme.Hom.residueFieldMap_congr hg p0
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_id] at key
  have hb : Function.Bijective ((Spec (.of k)).residueFieldCongr
      (show (g ≫ π) p0 = (𝟙 (Spec (.of k)) : _ ⟶ _) p0 by rw [hg])).hom.hom :=
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  obtain ⟨a, ha⟩ := hb.2 b
  refine ⟨π.residueFieldMap (g p0) a, ?_⟩
  have := congrArg (fun F => F.hom a) key
  simp only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply] at this
  exact this.trans ha

/-- **Fibre bridge.**  Let `W` be the pullback of `φ : Z ⟶ Y` along a `k`-point `g` of `Y` with
`κ(g p0) ≅ κ(p0)`.  Then the (scheme-theoretic) fibre of `φ` at `g p0` is geometrically normal iff
`W` is normal (`k = k̄`). -/
theorem isGeometricallyNormal_fiber_iff_isNormal [IsAlgClosed k] {W Z Y : Scheme.{u}}
    (f' : W ⟶ Spec (.of k)) (φ : Z ⟶ Y) (g : Spec (.of k) ⟶ Y) (i : W ⟶ Z)
    (h : IsPullback i f' φ g) (p0 : Spec (.of k)) [IsIso (g.residueFieldMap p0)] :
    IsGeometricallyNormal (k := Y.residueField (g p0)) (φ.fiberToSpecResidueField (g p0)) ↔ IsNormal W := by
  haveI := isAlgClosed_residueField g p0
  have hp := isPullback_fiberToSpecResidueField_of_isPullback h p0
  haveI : IsIso (Spec.map (g.residueFieldMap p0)) := inferInstance
  haveI := hp.isIso_fst_of_isIso
  haveI := isIso_fromSpecResidueField_of_field' k p0
  have hι : IsIso (f'.fiberι p0) := by
    show IsIso (pullback.fst f' ((Spec (.of k)).fromSpecResidueField p0)); infer_instance
  rw [isGeometricallyNormal_iff_isNormal (k := Y.residueField (g p0))]
  exact (isNormal_iff_of_iso (asIso (pullback.map f' ((Spec (.of k)).fromSpecResidueField p0)
    φ (Y.fromSpecResidueField (g p0)) i (Spec.map (g.residueFieldMap p0)) g _ _)).symm).trans
    (isNormal_iff_of_iso (@asIso _ _ _ _ (f'.fiberι p0) hι))

end KLOS.Ji.NormalFibre
