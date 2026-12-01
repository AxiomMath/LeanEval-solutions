module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Basic
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness

set_option maxSynthPendingDepth 3

/-!
# E2b, algebraic part: flatness after localization

If `B_f` is free over `R_f`, then for every `t` with `f ∣ t`, the localization `B_t` is flat over
`R_t` (whenever `C` is a localization of `B` away from `t` carrying an `R_t`-algebra structure).
Combined with generic freeness (Stacks 051R) this gives the affine form of generic flatness.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.MordellWeil.Weak.Spreading.E2b

open Module

/-- Flatness of `C = B_t` over `R_t`, given freeness of `B_f` over `R_f` and `f ∣ t`. -/
theorem flat_of_free_away {R : Type u} [CommRing R] (f t : R) (hft : f ∣ t)
    (Rf R₃ B Bf C : Type u) [CommRing Rf] [CommRing R₃] [CommRing B] [CommRing Bf] [CommRing C]
    [Algebra R Rf] [IsLocalization.Away f Rf] [Algebra R R₃] [IsLocalization.Away t R₃]
    [Algebra R B] [Algebra B Bf] [Algebra R Bf] [IsScalarTower R B Bf]
    [IsLocalization.Away (algebraMap R B f) Bf] [Algebra Rf Bf] [IsScalarTower R Rf Bf]
    (hfree : Module.Free Rf Bf)
    [Algebra B C] [Algebra R C] [IsScalarTower R B C] [IsLocalization.Away (algebraMap R B t) C]
    [Algebra R₃ C] [IsScalarTower R R₃ C] :
    Module.Flat R₃ C := by
  classical
  obtain ⟨u, hu⟩ := hft
  -- `f` is a unit in `R₃` and in `C`
  have hfR₃ : IsUnit (algebraMap R R₃ f) :=
    isUnit_of_mul_isUnit_left (y := algebraMap R R₃ u)
      (by rw [← map_mul, ← hu]; exact IsLocalization.Away.algebraMap_isUnit t)
  have hfC : IsUnit (algebraMap R C f) := by
    rw [IsScalarTower.algebraMap_apply R R₃ C]; exact hfR₃.map _
  -- `Rf → R₃`
  letI : Algebra Rf R₃ := (IsLocalization.Away.lift f hfR₃).toAlgebra
  haveI : IsScalarTower R Rf R₃ := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  letI : Algebra Rf C := ((algebraMap R₃ C).comp (algebraMap Rf R₃)).toAlgebra
  haveI : IsScalarTower Rf R₃ C := IsScalarTower.of_algebraMap_eq fun x => rfl
  -- `Bf → C`
  have hfBC : IsUnit (algebraMap B C (algebraMap R B f)) := by
    rw [← IsScalarTower.algebraMap_apply R B C]; exact hfC
  letI : Algebra Bf C := (IsLocalization.Away.lift (algebraMap R B f) hfBC).toAlgebra
  haveI : IsScalarTower B Bf C := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
  haveI : IsScalarTower R Bf C := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R B Bf, IsScalarTower.algebraMap_apply R B C,
      IsScalarTower.algebraMap_apply B Bf C]
  haveI : IsScalarTower Rf Bf C := IsScalarTower.of_algebraMap_eq fun x => by
    have := IsLocalization.ringHom_ext (Submonoid.powers f)
      (j := (algebraMap R₃ C).comp (algebraMap Rf R₃))
      (k := (algebraMap Bf C).comp (algebraMap Rf Bf)) (by
        ext y
        simp only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply]
        rw [← IsScalarTower.algebraMap_apply R Rf R₃, ← IsScalarTower.algebraMap_apply R R₃ C,
          ← IsScalarTower.algebraMap_apply R Rf Bf, ← IsScalarTower.algebraMap_apply R Bf C])
    exact DFunLike.congr_fun this x
  haveI : IsLocalization.Away (algebraMap B C (algebraMap R B f)) C :=
    IsLocalization.away_of_isUnit_of_bijective C hfBC Function.bijective_id
  haveI : IsLocalization.Away (algebraMap B Bf (algebraMap R B t)) C :=
    IsLocalization.Away.commutes Bf C C (algebraMap R B f) (algebraMap R B t)
  haveI : Module.Flat Rf Bf := inferInstance
  haveI : Module.Flat Bf C := IsLocalization.flat C
    (Submonoid.powers (algebraMap B Bf (algebraMap R B t)))
  haveI : Module.Flat Rf C := Module.Flat.trans Rf Bf C
  haveI : IsLocalization.Away (algebraMap R R₃ f) R₃ :=
    IsLocalization.away_of_isUnit_of_bijective R₃ hfR₃ Function.bijective_id
  haveI : IsLocalization.Away (algebraMap R Rf t) R₃ :=
    IsLocalization.Away.commutes Rf R₃ R₃ f t
  exact (Module.flat_iff_of_isLocalization R₃ (Submonoid.powers (algebraMap R Rf t)) C).mpr
    inferInstance

open scoped TensorProduct

/-- Affine generic flatness (Stacks 051R + localization): `R` a Noetherian domain, `R₁ = R[1/s]`,
`B` a finite type `R₁`-algebra.  There is `f ≠ 0` such that for all `t` with `f ∣ t` and every
`R₃ = R[1/t]` that is an `R₁`-algebra, `B ⊗[R₁] R₃` is flat over `R₃`. -/
theorem exists_flat_tensor {R R₁ B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing R₁] [Algebra R R₁] (s : R) [IsLocalization.Away s R₁]
    [CommRing B] [Algebra R₁ B] [Algebra R B] [IsScalarTower R R₁ B] [Algebra.FiniteType R B] :
    ∃ f : R, f ≠ 0 ∧ ∀ t : R, f ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃],
      (Algebra.TensorProduct.includeRight.toRingHom : R₃ →+* B ⊗[R₁] R₃).Flat := by
  classical
  obtain ⟨f, hf, hfree⟩ : ∃ f : R, f ≠ 0 ∧ ∀ (Rf : Type u) [CommRing Rf] [Algebra R Rf]
      [IsLocalization.Away f Rf] (Mf : Type u) [AddCommGroup Mf] [Module R Mf] [Module Rf Mf]
      [IsScalarTower R Rf Mf] (g : B →ₗ[R] Mf) [IsLocalizedModule (Submonoid.powers f) g],
      Module.Free Rf Mf :=
    Module.exists_ne_zero_free_localizedModule_away (R := R) (S := B) (M := B)
  refine ⟨f, hf, fun t hft R₃ _ _ _ _ _ => ?_⟩
  let Rf := Localization.Away f
  let Bf := Localization.Away (algebraMap R B f)
  have hfB : IsUnit (algebraMap B Bf (algebraMap R B f)) := IsLocalization.Away.algebraMap_isUnit _
  letI : Algebra Rf Bf := (IsLocalization.Away.lift f
    (g := (algebraMap B Bf).comp (algebraMap R B)) hfB).toAlgebra
  haveI : IsScalarTower R Rf Bf := IsScalarTower.of_algebraMap_eq fun x => by
    simp [RingHom.algebraMap_toAlgebra]
    exact IsScalarTower.algebraMap_apply R B Bf x
  haveI : IsLocalizedModule (Submonoid.powers f)
      (IsScalarTower.toAlgHom R B Bf).toLinearMap :=
    (isLocalizedModule_iff_isLocalization (S := Submonoid.powers f) (A := B) (Aₛ := Bf)).mpr
      inferInstance
  have hfr : Module.Free Rf Bf := hfree Rf Bf (IsScalarTower.toAlgHom R B Bf).toLinearMap
  -- the tensor product as a localization of `B`
  letI : Algebra R₃ (B ⊗[R₁] R₃) := Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower R₁ R₃ (B ⊗[R₁] R₃) := inferInstance
  haveI : IsScalarTower R B (B ⊗[R₁] R₃) := inferInstance
  haveI : IsScalarTower R R₃ (B ⊗[R₁] R₃) := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R R₁ (B ⊗[R₁] R₃),
      IsScalarTower.algebraMap_apply R₁ R₃ (B ⊗[R₁] R₃), ← IsScalarTower.algebraMap_apply R R₁ R₃]
  have hsR₃ : IsUnit (algebraMap R R₃ s) := by
    rw [IsScalarTower.algebraMap_apply R R₁ R₃]
    exact (IsLocalization.Away.algebraMap_isUnit s).map _
  haveI : IsLocalization.Away (algebraMap R R₃ s) R₃ :=
    IsLocalization.away_of_isUnit_of_bijective R₃ hsR₃ Function.bijective_id
  haveI : IsLocalization.Away (algebraMap R R₁ t) R₃ :=
    IsLocalization.Away.commutes R₁ R₃ R₃ s t
  haveI : IsLocalization.Away (algebraMap R B t) (B ⊗[R₁] R₃) := by
    have h := IsLocalization.tensor (R := R₁) (A := R₃) (S := B)
      (Submonoid.powers (algebraMap R R₁ t))
    rw [IsScalarTower.algebraMap_apply R R₁ B]
    simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using h
  have := flat_of_free_away f t hft Rf R₃ B Bf (B ⊗[R₁] R₃) hfr
  exact (RingHom.flat_algebraMap_iff).mpr this

end KLOS.MordellWeil.Weak.Spreading.E2b

end
