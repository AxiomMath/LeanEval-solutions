module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeronAlg

set_option maxSynthPendingDepth 3

/-!
# `n`-torsion of `A(K)` is finite (any field of characteristic `0`), and the point-level
quasi-section argument used in `LangNeron.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.LN

open KLOS.MordellWeil.Weak

section
variable {K : Type u} [Field K] [CharZero K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety K A] (Kb : Type u) [Field Kb] [Algebra K Kb]

theorem toBaseChange_pow_eq_one (n : ℕ) (x : ptsOver K Kb ⟶ A) (hx : x ^ n = 1) :
    toBaseChange A Kb x ^ n = 1 := by
  have hone : (1 : 𝟙_ (Over (Spec (.of Kb))) ⟶ baseChange A Kb) =
      (Stacks.Groupoids.pointBaseChange A Kb 0).toMul := by
    rw [map_zero, toMul_zero]
  set g := baseHom (K := K) Kb
  have hmap : (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ n) =
      ((𝟙 (baseChange A Kb) : baseChange A Kb ⟶ baseChange A Kb)) ^ n := by
    have h : (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ n) =
        ((Over.pullback g).map (𝟙 A)) ^ n :=
      ((Over.pullback g).homMonoidHom (X := A) (M := A)).map_pow (𝟙 A) n
    rw [h, CategoryTheory.Functor.map_id]
  have hxl : x.left ≫ ((𝟙 A : A ⟶ A) ^ n).left = g ≫ (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A).left := by
    have h1 : x ≫ (𝟙 A : A ⟶ A) ^ n = 1 := by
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

theorem finite_torsion_algClosed [IsAlgClosed Kb] (n : ℕ) (hn : 0 < n) :
    Finite {x : Pts A Kb // n • x = 0} := by
  haveI : CharZero Kb := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  have hu : IsUnit ((n : ℕ) : Kb) := by simp [isUnit_iff_ne_zero, hn.ne']
  have hfin := Stacks.Groupoids.finite_torsionBy_of_isUnit (baseChange A Kb) n hu
  refine Finite.of_injective (β := Submodule.torsionBy ℤ
    (Additive (𝟙_ (Over (Spec (.of Kb))) ⟶ baseChange A Kb)) ((n : ℕ) : ℤ))
    (fun x => ⟨Additive.ofMul (toBaseChange A Kb x.1.toMul), ?_⟩) ?_
  · have hx : x.1.toMul ^ n = 1 := by
      have := congrArg Additive.toMul x.2
      simpa using this
    exact (Stacks.Groupoids.mem_torsionBy_int_iff_pow _ n).mpr
      (toBaseChange_pow_eq_one A Kb n _ hx)
  · intro x y h
    apply Subtype.ext
    apply Additive.toMul.injective
    exact toBaseChange_injective A Kb (Additive.ofMul.injective (congrArg Subtype.val h))

end

variable {K : Type u} [Field K] [CharZero K] (A : Over (Spec (.of K))) [GrpObj A]
  [IsCommMonObj A] [IsAbelianVariety K A]

/-- The `n`-torsion of `A(K)` is finite for an abelian variety over a field of characteristic `0`. -/
theorem finite_pts_torsion (n : ℕ) (hn : 0 < n) : Finite {x : Pts A K // n • x = 0} := by
  let Kb := AlgebraicClosure K
  haveI : Finite {x : Pts A Kb // n • x = 0} := finite_torsion_algClosed A Kb n hn
  refine Finite.of_injective (fun x : {x : Pts A K // n • x = 0} =>
    (⟨Pts.map (Algebra.ofId K Kb) x.1, by rw [← map_nsmul, x.2, map_zero]⟩ :
      {x : Pts A Kb // n • x = 0})) ?_
  intro x y h
  exact Subtype.ext (pts_map_injective A Kb (congrArg Subtype.val h))


section
variable {L : Type u} [Field L] [CharZero L] {J B : Over (Spec (.of L))} [GrpObj J] [GrpObj B]
  [IsCommMonObj B] [IsAbelianVariety L B]

/-- Pushforward of points along a homomorphism. -/
def ptsHom (f : J ⟶ B) [IsMonHom f] [IsCommMonObj J] : Pts J L →+ Pts B L where
  toFun x := Additive.ofMul (x.toMul ≫ f)
  map_zero' := by
    refine congrArg Additive.ofMul ?_
    change (1 : ptsOver L L ⟶ J) ≫ f = 1
    exact MonObj.one_comp f
  map_add' x y := congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f)

/-- Step (C): if `m • B(L) ⊆ f(J(L))` for a homomorphism `f : J → B` and `J(L)` is finitely
generated, then so is `B(L)`. -/
theorem fg_pts_of_quasi_section [IsCommMonObj J] (f : J ⟶ B) [IsMonHom f] (m : ℕ) (hm : 0 < m)
    (hq : ∀ b : Pts B L, ∃ j : Pts J L, Additive.ofMul (j.toMul ≫ f) = m • b)
    (hJ : AddGroup.FG (Pts J L)) : AddGroup.FG (Pts B L) :=
  addGroup_fg_of_nsmul_le m hm (finite_pts_torsion B m hm) (ptsHom f).range
    (addGroup_fg_range _ hJ) (fun b => by
      obtain ⟨j, hj⟩ := hq b
      exact ⟨j, hj⟩)
end

end KLOS.MordellWeil.LN

end
