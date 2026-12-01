module

public import StacksFrontier.AlgebraicGeometry.Curves.PrescribedLowCohomologyFieldExtension
public import StacksFrontier.AlgebraicGeometry.Picard.AbelMapSurjective
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponents

set_option maxSynthPendingDepth 3

/-!
# Cohomology dimensions of Picard classes over a field

For a proper scheme `f : Z ⟶ Spec K` over a field and a Picard class `x`, `crank f x n` is
`dim_K Hⁿ(Z, 𝓛)` for the chosen representative `𝓛` of `x`.  It is invariant under pullback along
any pullback square (flat base change, `Stacks.PicardCurve.classFibreRank_schemePullbackClass`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Jacobian.PicFin

/-- `dim_K Hⁿ(Z, 𝓛)` for the chosen representative `𝓛` of a Picard class. -/
def crank {K : Type u} [Field K] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
    (x : Stacks.Picard.ofScheme Z) (n : ℕ) : ℕ :=
  Module.finrank K (cohomologyOverField K f (Stacks.PicardCurve.rep x) n)

/-- The class `x` is *normalized*: `h¹ = 0`, `h⁰ = 1`. -/
def IsNorm {K : Type u} [Field K] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
    (x : Stacks.Picard.ofScheme Z) : Prop :=
  crank f x 1 = 0 ∧ crank f x 0 = 1

theorem crank_eq_classFibreRank {K : Type u} [Field K] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
    [IsProper f] (x : Stacks.Picard.ofScheme Z) (s : Spec (.of K)) (n : ℕ) :
    crank f x n = Stacks.PicardCurve.classFibreRank f x s n :=
  Stacks.AbelMap.finrank_cohomologyOverField_eq_fibreCohomology f _ s n

/-- Cohomology dimensions of classes are invariant under pullback along a cartesian square. -/
theorem crank_pullback {K K' : Type u} [Field K] [Field K'] {Z Z' : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) (f' : Z' ⟶ Spec (.of K')) (q : Z' ⟶ Z) (h : Spec (.of K') ⟶ Spec (.of K))
    (hq : IsPullback q f' f h) [IsProper f] (x : Stacks.Picard.ofScheme Z) (n : ℕ) :
    crank f' (Stacks.Picard.schemePullbackClass q x) n = crank f x n := by
  have : IsProper f' := MorphismProperty.of_isPullback hq ‹_›
  obtain ⟨s'⟩ : Nonempty (Spec (.of K')) := inferInstance
  rw [crank_eq_classFibreRank f' _ s', crank_eq_classFibreRank f x (h s'),
    Stacks.PicardCurve.classFibreRank_schemePullbackClass f q f' h hq x s' n]

theorem isNorm_pullback {K K' : Type u} [Field K] [Field K'] {Z Z' : Scheme.{u}}
    (f : Z ⟶ Spec (.of K)) (f' : Z' ⟶ Spec (.of K')) (q : Z' ⟶ Z) (h : Spec (.of K') ⟶ Spec (.of K))
    (hq : IsPullback q f' f h) [IsProper f] (x : Stacks.Picard.ofScheme Z) :
    IsNorm f' (Stacks.Picard.schemePullbackClass q x) ↔ IsNorm f x := by
  simp only [IsNorm, crank_pullback f f' q h hq]

/-- The cohomology dimension of the class of an invertible module is that of the module. -/
theorem crank_picardClass {K : Type u} [Field K] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
    (L : Z.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible Z.presheaf
      (Stacks.RingedSpace.structureIsSheaf Z.toRingedSpace) L) (n : ℕ) :
    crank f (Stacks.SheafOfModules.picardClass Z.presheaf
      (Stacks.RingedSpace.structureIsSheaf Z.toRingedSpace) L hL) n =
      Module.finrank K (cohomologyOverField K f L n) :=
  LinearEquiv.finrank_eq (Stacks.FibreCohomology.cohomologyOverFieldMapIso K f
    (Stacks.PicardCurve.nonempty_rep_picardClass_iso L hL).some n).toLinearEquiv

theorem finrank_eq_zero_of_isZero {K : Type u} [Field K] {M : ModuleCat.{u} K} (h : IsZero M) :
    Module.finrank K M = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton

end KLOS.MordellWeil.Jacobian.PicFin

end
