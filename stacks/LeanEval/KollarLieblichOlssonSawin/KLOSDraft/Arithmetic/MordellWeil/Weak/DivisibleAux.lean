module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Defs
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.SeparablyClosedDivisiblePoints
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowEtaleOfIsUnit
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.TorsionPoints

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for the geometric nodes `D1`–`D4`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak

variable {K : Type u} [Field K] [CharZero K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety K A] (Kb : Type u) [Field Kb] [Algebra K Kb]

theorem toMul_two_nsmul (x : Pts A Kb) :
    (2 • x).toMul = x.toMul ≫ ((𝟙 A : A ⟶ A) ^ (2 : ℕ)) := by
  rw [MonObj.comp_pow, Category.comp_id]; rfl

theorem exists_two_nsmul_eq [IsAlgClosed Kb] (x : Pts A Kb) : ∃ y : Pts A Kb, 2 • y = x := by
  have hd : IsUnit (((2 : ℤ) : ℤ) : K) := by
    simp [isUnit_iff_ne_zero]
  have hE : Etale ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left :=
    Stacks.Groupoids.etale_zpow_id_left_of_isUnit A 2 hd
  have hS : Surjective ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left :=
    Stacks.Groupoids.surjective_zpow_id_left_of_etale A 2 hE
  set f := ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left with hf
  set x0 : Spec (.of Kb) ⟶ A.left := x.toMul.left with hx0
  obtain ⟨p, -⟩ := (pullback.snd f x0).surjective
    (Nonempty.some (inferInstanceAs (Nonempty ↥(Spec (CommRingCat.of Kb)))))
  obtain ⟨s, hs⟩ := exists_comp_eq_id_of_etale_of_isSepClosed Kb (pullback.snd f x0) p
  have hw : (s ≫ pullback.fst f x0) ≫ A.hom = (ptsOver K Kb).hom := by
    have hfh : f ≫ A.hom = A.hom := Stacks.Groupoids.zpow_id_left_comp_hom A 2
    calc (s ≫ pullback.fst f x0) ≫ A.hom
        = s ≫ (pullback.fst f x0 ≫ f) ≫ A.hom := by simp only [Category.assoc, hfh]
      _ = s ≫ (pullback.snd f x0 ≫ x0) ≫ A.hom := by rw [pullback.condition]
      _ = x0 ≫ A.hom := by
        rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp]
      _ = _ := ?_
    exact Over.w x.toMul
  refine ⟨Additive.ofMul (Over.homMk (s ≫ pullback.fst f x0) hw), ?_⟩
  apply Additive.toMul.injective
  rw [toMul_two_nsmul]
  apply Over.OverMorphism.ext
  change (s ≫ pullback.fst f x0) ≫ ((𝟙 A : A ⟶ A) ^ (2 : ℕ)).left = x0
  rw [← zpow_natCast]
  simp only [Nat.cast_ofNat]
  rw [Category.assoc, ← hf, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-! ### Passing to the base change `A_{Kb}` -/

/-- The base change morphism `Spec Kb ⟶ Spec K`. -/
abbrev baseHom : Spec (.of Kb) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K Kb))

/-- The base change `A_{Kb}` of `A`. -/
abbrev baseChange : Over (Spec (.of Kb)) := (Over.pullback (baseHom (K := K) Kb)).obj A

/-- A `Kb`-point of `A` (over `K`) gives a `Kb`-point of `A_{Kb}`. -/
def toBaseChange (x : ptsOver K Kb ⟶ A) : 𝟙_ (Over (Spec (.of Kb))) ⟶ baseChange A Kb :=
  Over.homMk (pullback.lift x.left (𝟙 _) (by rw [Category.id_comp]; exact Over.w x))
    (by exact pullback.lift_snd _ _ _)

theorem toBaseChange_left_fst (x : ptsOver K Kb ⟶ A) :
    (toBaseChange A Kb x).left ≫ pullback.fst A.hom (baseHom (K := K) Kb) = x.left := by
  exact pullback.lift_fst _ _ _

theorem toBaseChange_injective : Function.Injective (toBaseChange A Kb) := by
  intro x y h
  apply Over.OverMorphism.ext
  rw [← toBaseChange_left_fst A Kb x, ← toBaseChange_left_fst A Kb y, h]

theorem toBaseChange_pow_two_eq_one (x : ptsOver K Kb ⟶ A) (hx : x ^ 2 = 1) :
    toBaseChange A Kb x ^ 2 = 1 := by
  have hone : (1 : 𝟙_ (Over (Spec (.of Kb))) ⟶ baseChange A Kb) =
      (Stacks.Groupoids.pointBaseChange A Kb 0).toMul := by
    rw [map_zero, toMul_zero]
  set g := baseHom (K := K) Kb
  have hmap : (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ (2 : ℕ)) =
      ((𝟙 (baseChange A Kb) : baseChange A Kb ⟶ baseChange A Kb)) ^ 2 := by
    have h : (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ (2 : ℕ)) =
        ((Over.pullback g).map (𝟙 A)) ^ 2 :=
      ((Over.pullback g).homMonoidHom (X := A) (M := A)).map_pow (𝟙 A) 2
    rw [h, CategoryTheory.Functor.map_id]
  have hxl : x.left ≫ ((𝟙 A : A ⟶ A) ^ (2 : ℕ)).left = g ≫ (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left := by
    have h1 : x ≫ (𝟙 A : A ⟶ A) ^ (2 : ℕ) = 1 := by
      rw [MonObj.comp_pow, Category.comp_id]; exact hx
    have h2 := congrArg Over.Hom.left h1
    rw [Over.comp_left] at h2
    rw [h2]
    have : (1 : ptsOver K Kb ⟶ A) = toUnit (ptsOver K Kb) ≫ (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A) :=
      (MonObj.comp_one _).symm
    rw [this, Over.comp_left]
    congr 1
  rw [← Category.comp_id (toBaseChange A Kb x), ← MonObj.comp_pow, ← hmap, hone]
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  simp only [Over.pullback_map_left]
  rw [Stacks.Groupoids.pointBaseChange_left]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc,
      toBaseChange_left_fst, hxl, toMul_zero]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
    exact (toBaseChange A Kb x).w

theorem finite_two_torsion_aux [IsAlgClosed Kb] : Finite {x : Pts A Kb // 2 • x = 0} := by
  haveI : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  have hu : IsUnit ((2 : ℕ) : Kb) := by simp [isUnit_iff_ne_zero]
  have hfin := Stacks.Groupoids.finite_torsionBy_of_isUnit (baseChange A Kb) 2 hu
  refine Finite.of_injective (β := Submodule.torsionBy ℤ
    (Additive (𝟙_ (Over (Spec (.of Kb))) ⟶ baseChange A Kb)) ((2 : ℕ) : ℤ))
    (fun x => ⟨Additive.ofMul (toBaseChange A Kb x.1.toMul), ?_⟩) ?_
  · have hx : x.1.toMul ^ 2 = 1 := by
      have := congrArg Additive.toMul x.2
      simpa using this
    exact (Stacks.Groupoids.mem_torsionBy_int_iff_pow _ 2).mpr
      (toBaseChange_pow_two_eq_one A Kb _ hx)
  · intro x y h
    apply Subtype.ext
    apply Additive.toMul.injective
    exact toBaseChange_injective A Kb (Additive.ofMul.injective (congrArg Subtype.val h))

end KLOS.MordellWeil.Weak

end
