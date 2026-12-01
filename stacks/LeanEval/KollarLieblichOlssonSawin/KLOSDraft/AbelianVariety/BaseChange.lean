module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Kernel
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Degree
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange

set_option maxSynthPendingDepth 3

/-!
# AV-A6: base change of abelian varieties along field extensions

The dimension of an abelian variety does not change under base field extension, by comparing the
rank `2 ^ (2 g)` of `[2]` before and after base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace KLOS.AV

variable {S T : Scheme.{u}} (g : T ⟶ S)

theorem pullback_map_zpow {A : Over S} [GrpObj A] (n : ℤ) :
    (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ n) = (𝟙 ((Over.pullback g).obj A)) ^ n := by
  have := map_zpow (Functor.homMonoidHom (Over.pullback g) (X := A) (M := A)) (𝟙 A) n
  simpa using this

theorem isPullback_pullback_map {A B : Over S} (f : A ⟶ B) :
    IsPullback (pullback.fst A.hom g) ((Over.pullback g).map f).left f.left
      (pullback.fst B.hom g) := by
  have hw : ((Over.pullback g).map f).left ≫ pullback.fst B.hom g =
      pullback.fst A.hom g ≫ f.left := by
    show pullback.lift _ _ _ ≫ _ = _
    exact pullback.lift_fst _ _ _
  have hs : ((Over.pullback g).map f).left ≫ pullback.snd B.hom g = pullback.snd A.hom g := by
    show pullback.lift _ _ _ ≫ _ = _
    exact pullback.lift_snd _ _ _
  have h1 : IsPullback (pullback.fst A.hom g)
      (((Over.pullback g).map f).left ≫ pullback.snd B.hom g) (f.left ≫ B.hom) g := by
    rw [hs, Over.w f]
    exact IsPullback.of_hasPullback A.hom g
  exact IsPullback.of_bot h1 hw.symm (IsPullback.of_hasPullback B.hom g)

/-- **The dimension of an abelian variety is invariant under extension of the base field.** -/
theorem abelianVarietyDimension_pullback {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety k A] :
    Stacks.Groupoids.abelianVarietyDimension
      ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k K)))).obj A) =
    Stacks.Groupoids.abelianVarietyDimension A := by
  set g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  set AK := (Over.pullback g).obj A
  have h1 := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id k A 2 (by norm_num)
  have h2 := Stacks.Groupoids.isFiniteLocallyFreeOfRank_zpow_id K AK 2 (by norm_num)
  have h3 : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      ((𝟙 AK : AK ⟶ AK) ^ (2 : ℤ)).left
      ((2 : ℤ).natAbs ^ (2 * Stacks.Groupoids.abelianVarietyDimension A)) := by
    have e : (𝟙 AK : AK ⟶ AK) ^ (2 : ℤ) = (Over.pullback g).map ((𝟙 A : A ⟶ A) ^ (2 : ℤ)) :=
      (pullback_map_zpow g 2).symm
    rw [e]
    exact Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (isPullback_pullback_map g ((𝟙 A : A ⟶ A) ^ (2 : ℤ))) (f := ((𝟙 A : A ⟶ A) ^ (2 : ℤ)).left)
  have h4 := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.rank_eq_of_point _
    (η[AK].left (Classical.arbitrary (Spec (.of K)))) h2 h3
  have := Nat.pow_right_injective (le_refl 2) (by simpa using h4)
  exact this

end KLOS.AV

end
