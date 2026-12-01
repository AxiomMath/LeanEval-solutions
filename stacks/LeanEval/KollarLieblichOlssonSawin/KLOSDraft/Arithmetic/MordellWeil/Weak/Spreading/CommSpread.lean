module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.CommPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2a.Eq

set_option maxSynthPendingDepth 3

/-!
# Commutativity spreads out: sub-lemmas for `spread_comm`

`spread_comm` splits into
* `restrict_generic_isComm` (L2): the generic fibre `𝒢_{K'}` is commutative, because
  `𝒢(T) ≅ A(T)` as groups for every `K'`-algebra `T` and `A` is commutative;
* `isComm_of_generic_isComm` (L1, EGA IV₃ 8.8.2.5): for a group scheme `𝒢/Spec R₁` of finite
  presentation (`R₁ = R[1/s]`, `R` a domain with fraction field `K'`), commutativity of `𝒢_{K'}`
  implies commutativity of `𝒢_{R[1/t]}` for all `t` divisible by a suitable `t₀ ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak
open KLOS.Neron.Spec (PtsAt)

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']
  {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Algebra R K'] [IsFractionRing R K']

/-- **(L2)** The generic fibre of a spreading datum is commutative when `A` is. -/
theorem restrict_generic_isComm (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    (R₁ : Type u) [CommRing R₁] [Algebra R₁ K'] (D : SpreadData K' R₁ A) :
    IsCommMonObj (restrictGrpObj K' D.𝒢) := by
  refine isCommMonObj_of_pts_comm _ fun T _ ψ a b => ?_
  letI : Algebra K' T := ψ.toAlgebra
  have hcomm : ∀ p q : PtsAt D.𝒢 (modelHomG K' R₁ T), p * q = q * p := fun p q =>
    (D.gen.e T).injective (by rw [map_mul, map_mul, mul_comm])
  let f := specAlg R₁ K'
  let Y : Over (Spec (.of K')) := Over.mk (Spec.map (CommRingCat.ofHom ψ))
  let adj := Over.mapPullbackAdj f
  let w : (Over.mk (Spec.map (CommRingCat.ofHom (modelHomG K' R₁ T))) : Over (Spec (.of R₁))) ⟶
      (Over.map f).obj Y :=
    Over.homMk (𝟙 _) (by
      simp only [Over.mk_hom, Over.map_obj_left, Over.map_obj_hom, Category.id_comp, f, Y, specAlg]
      rw [← Spec.map_comp]; rfl)
  haveI : IsIso w := by
    refine ⟨Over.homMk (𝟙 _) ?_, ?_, ?_⟩
    · simp only [Over.mk_hom, Over.map_obj_left, Over.map_obj_hom, Category.id_comp, f, Y, specAlg]
      rw [← Spec.map_comp]; rfl
    · ext; simp [w]
    · ext; simp [w]
  have hmul : ∀ x y : (Over.map f).obj Y ⟶ D.𝒢, w ≫ (x * y) = (w ≫ x) * (w ≫ y) := by
    intro x y
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
  have h1 := homEquiv_pullback_mul f D.𝒢 Y a b
  have h2 := homEquiv_pullback_mul f D.𝒢 Y b a
  refine (adj.homEquiv Y D.𝒢).symm.injective (h1.trans (Eq.trans ?_ h2.symm))
  rw [← cancel_epi w, hmul, hmul]
  exact hcomm _ _

/-- **(L1a, EGA IV₃ 8.8.2.5, EXTERNAL)** Two morphisms `f, g : X ⟶ Y` over `Spec R₁`, with `X`
of finite presentation and `Y` locally of finite presentation over `Spec R₁`, which agree after
base change to `Spec K' = lim_t Spec R[1/t]` agree after base change to `Spec R[1/t]` for all `t`
divisible by some `t₀ ≠ 0`. -/
theorem eq_of_generic_eq (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (X Y : Over (Spec (.of R₁))) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom]
    [QuasiSeparated X.hom] [LocallyOfFinitePresentation Y.hom] [QuasiCompact Y.hom]
    [QuasiSeparated Y.hom] (f g : X ⟶ Y)
    (h : (Over.pullback (specAlg R₁ K')).map f = (Over.pullback (specAlg R₁ K')).map g) :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      (Over.pullback (specAlg R₁ R₃)).map f = (Over.pullback (specAlg R₁ R₃)).map g := by
  have hs : s ≠ 0 := by
    rintro rfl
    have h1 : IsUnit (algebraMap R R₁ 0) := IsLocalization.Away.algebraMap_isUnit (S := R₁) 0
    rw [map_zero] at h1
    have h2 := congrArg (algebraMap R₁ K') (isUnit_zero_iff.mp h1)
    simp at h2
  obtain ⟨t₀, ht₀, H⟩ := E2a.exists_eq_stage (K' := K') hs X Y f g h
  exact ⟨t₀, ht₀, fun t ht R₃ _ _ _ _ _ _ _ _ => H t ht R₃⟩

/-- **(L1, EGA IV₃ 8.8.2.5)** Commutativity of the generic fibre spreads to `R[1/t₀]`. -/
theorem isComm_of_generic_isComm (s : R) (R₁ : Type u) [CommRing R₁] [Algebra R R₁]
    [IsLocalization.Away s R₁] [Algebra R₁ K'] [IsScalarTower R R₁ K']
    (𝒢 : Over (Spec (.of R₁))) [GrpObj 𝒢] [LocallyOfFinitePresentation 𝒢.hom]
    [QuasiCompact 𝒢.hom] [QuasiSeparated 𝒢.hom] [IsCommMonObj (restrictGrpObj K' 𝒢)] :
    ∃ t₀ : R, t₀ ≠ 0 ∧ ∀ t : R, t₀ ∣ t → ∀ (R₃ : Type u) [CommRing R₃] [Algebra R R₃]
      [IsLocalization.Away t R₃] [Algebra R₁ R₃] [IsScalarTower R R₁ R₃] [Algebra R₃ K']
      [IsScalarTower R R₃ K'] [IsScalarTower R₁ R₃ K'],
      IsCommMonObj (restrictGrpObj R₃ 𝒢) := by
  have hhom : (𝒢 ⊗ 𝒢).hom = pullback.fst 𝒢.hom 𝒢.hom ≫ 𝒢.hom := rfl
  haveI : LocallyOfFinitePresentation (𝒢 ⊗ 𝒢).hom := by rw [hhom]; infer_instance
  haveI : QuasiCompact (𝒢 ⊗ 𝒢).hom := by rw [hhom]; infer_instance
  haveI : QuasiSeparated (𝒢 ⊗ 𝒢).hom := by rw [hhom]; infer_instance
  have := ‹IsCommMonObj (restrictGrpObj K' 𝒢)›
  obtain ⟨t₀, ht₀, H⟩ := eq_of_generic_eq (K' := K') s R₁ (𝒢 ⊗ 𝒢) 𝒢 MonObj.mul
    ((β_ 𝒢 𝒢).hom ≫ MonObj.mul)
    (((isCommMonObj_map_iff (Over.pullback (specAlg R₁ K')) 𝒢).2 (by exact this)).symm)
  refine ⟨t₀, ht₀, fun t ht R₃ _ _ _ _ _ _ _ _ => ?_⟩
  exact (isCommMonObj_map_iff (Over.pullback (specAlg R₁ R₃)) 𝒢).1 (H t ht R₃).symm

end KLOS.MordellWeil.Weak.Spreading

end
