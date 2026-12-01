module

public import Mathlib.AlgebraicGeometry.Fiber
public import StacksFrontier.AlgebraicGeometry.AmpleFibreNeighbourhood.FibreMorphismRestrict
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.OpenLocus
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.UpperSemicontinuity

set_option maxSynthPendingDepth 3

/-!
# Bridges to the StacksDraft API used by N3.3.a

* geometric reducedness of the fibre of `f ∣_ U` is that of `f` (`fiberMorphismRestrictHom`),
* finite presentation is stable under restriction to an open of the base,
* the locus `{y | dim f⁻¹(y) + 2 ≤ d}` is open for a proper morphism (Stacks 0D4I).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

theorem isPullback_inv_of_isIso {C₀ : Type*} [Category C₀] {A B C D : C₀} (φ : A ⟶ B)
    (g' : A ⟶ C) (g : B ⟶ D) (s : C ⟶ D) [IsIso φ] [IsIso s] (e : g' ≫ s = φ ≫ g) :
    IsPullback (inv φ) g g' (inv s) := by
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

open Stacks.AmpleFibreNeighbourhood in
/-- Geometric reducedness of the fibre of the restriction of `f` over an open of the base is
that of the fibre of `f`. -/
theorem geometricallyReduced_fiber_morphismRestrict_iff {Z Y : Scheme.{u}} (f : Z ⟶ Y)
    (U : Y.Opens) (y : U) :
    GeometricallyReduced ((f ∣_ U).fiberToSpecResidueField y) ↔
      GeometricallyReduced (f.fiberToSpecResidueField y.1) := by
  have P := isPullback_fiberMorphismRestrictHom f U y.1 y.2
  haveI hS : IsIso (Spec.map (U.ι.residueFieldMap (⟨y.1, y.2⟩ : U.toScheme))) :=
    isIso_specMap_residueFieldMap_ι U y.1 y.2
  haveI hφ : IsIso (fiberMorphismRestrictHom f U y.1 y.2) :=
    isIso_fiberMorphismRestrictHom f U y.1 y.2
  constructor
  · intro h
    exact MorphismProperty.of_isPullback (P := fun _ _ f => GeometricallyReduced f)
      (isPullback_inv_of_isIso (fiberMorphismRestrictHom f U y.1 y.2) _ _
        (Spec.map (U.ι.residueFieldMap (⟨y.1, y.2⟩ : U.toScheme))) P.w.symm) h
  · intro h
    exact MorphismProperty.of_isPullback (P := fun _ _ f => GeometricallyReduced f) P h

theorem finitePresentation_morphismRestrict {Z Y : Scheme.{u}} (f : Z ⟶ Y)
    (hf : FinitePresentation f) (U : Y.Opens) : FinitePresentation (f ∣_ U) := by
  have := hf.locallyOfFinitePresentation
  have := hf.quasiCompact
  have := hf.quasiSeparated
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem withBot_add_two_le_bot (x : WithBot ℕ∞) : x + 2 ≤ ⊥ ↔ x < 0 := by
  induction x using WithBot.recBotCoe <;> simp

theorem withBot_add_two_le_top (x : WithBot ℕ∞) : x + 2 ≤ ((⊤ : ℕ∞) : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a => exact_mod_cast le_top

theorem withBot_add_two_le_natCast (x : WithBot ℕ∞) (m : ℕ) :
    x + 2 ≤ (((m : ℕ∞)) : WithBot ℕ∞) ↔ x < ((((m - 1 : ℕ) : ℕ∞)) : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have e : ((⊤ : ℕ∞) : WithBot ℕ∞) + 2 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        first | rfl | (norm_cast) | (norm_cast; exact top_add _) | simp
      rw [e]
      simp <;> first
        | exact ENat.coe_ne_top m
        | exact_mod_cast ENat.coe_ne_top m
        | exact WithBot.coe_ne_top
        | exact WithTop.coe_ne_top
        | exact fun h => ENat.coe_ne_top m h
        | exact fun h => WithTop.coe_ne_top h
        | (intro h; simp at h)
        | (intro h; cases h)
    | coe a =>
      have h : a + 2 ≤ m ↔ a < m - 1 := by omega
      have e : ((a : ℕ∞) : WithBot ℕ∞) + 2 = ((a + 2 : ℕ) : WithBot ℕ∞) := by
        rw [Nat.cast_add]; rfl
      rw [e]
      simp only [WithBot.coe_natCast, Nat.cast_le, Nat.cast_lt]
      exact h

/-- Upper semicontinuity of the fibre dimension, in the form used for the flatness locus. -/
theorem isOpen_fiberDimension_add_two_le {Z Y : Scheme.{u}} (f : Z ⟶ Y) [IsProper f]
    (d : WithBot ℕ∞) : IsOpen {y : Y | f.fiberDimension y + 2 ≤ d} := by
  have hlt : ∀ c, IsOpen {y : Y | f.fiberDimension y < c} := fun c =>
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_fiberDimension f) c
  induction d using WithBot.recBotCoe with
  | bot =>
    have : {y : Y | f.fiberDimension y + 2 ≤ ⊥} = {y | f.fiberDimension y < 0} :=
      Set.ext fun y => withBot_add_two_le_bot _
    rw [this]; exact hlt _
  | coe m =>
    induction m using ENat.recTopCoe with
    | top =>
      have : {y : Y | f.fiberDimension y + 2 ≤ ((⊤ : ℕ∞) : WithBot ℕ∞)} = Set.univ :=
        Set.eq_univ_of_forall fun y => withBot_add_two_le_top _
      rw [this]; exact isOpen_univ
    | coe m =>
      have : {y : Y | f.fiberDimension y + 2 ≤ (((m : ℕ∞)) : WithBot ℕ∞)} =
          {y | f.fiberDimension y < ((((m - 1 : ℕ) : ℕ∞)) : WithBot ℕ∞)} :=
        Set.ext fun y => withBot_add_two_le_natCast _ _
      rw [this]; exact hlt _

end KLOS

end
