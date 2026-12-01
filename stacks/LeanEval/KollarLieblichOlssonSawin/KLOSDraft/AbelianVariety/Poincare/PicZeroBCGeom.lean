module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroBCScheme
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL2Coherent
public import StacksFrontier.AlgebraicGeometry.Descent.VectorBundleCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# L2, step 4b: the fibre square at a rational point of `Y`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV.L2

variable {L : Type u} [Field L]

attribute [local instance 10000] HasDerivedCategory.standard

theorem isPullback_sliceX {X Y : Ob L} (y : 𝟙_ (Ob L) ⟶ Y) :
    IsPullback (sliceX Y y : X ⟶ X ⊗ Y).left X.hom (snd X Y).left y.left := by
  have hB : IsPullback (fst X Y).left (snd X Y).left X.hom Y.hom := by
    rw [Over.fst_left, Over.snd_left]
    exact IsPullback.of_hasPullback X.hom Y.hom
  have hc : (sliceX Y y : X ⟶ X ⊗ Y).left ≫ (fst X Y).left = 𝟙 X.left := by
    rw [← Over.comp_left]; simp [sliceX]
  have hy : y.left ≫ Y.hom = 𝟙 _ := by
    simpa using Over.w y
  have hout : IsPullback ((sliceX Y y : X ⟶ X ⊗ Y).left ≫ (fst X Y).left) X.hom X.hom
      (y.left ≫ Y.hom) := by
    rw [hc, hy]
    exact IsPullback.id_horiz _
  exact IsPullback.of_right hout (by
    have h1 : sliceX Y y ≫ snd X Y = toUnit X ≫ y := by simp [sliceX]
    have h2 : (toUnit X).left = X.hom := by simpa using Over.w (toUnit X)
    rw [← Over.comp_left, h1, Over.comp_left, h2]) hB

theorem isFlatFamily_of_isInvertible {Z S : Scheme.{u}} (h : Z ⟶ S) [IsProper h] [Flat h]
    [IsLocallyNoetherian Z] [IsLocallyNoetherian S] (E : Z.Modules)
    (hE : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf E) :
    FibreBetti.IsFlatFamily h E := by
  haveI hI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ E hE
  haveI hc : E.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z E
  haveI hq : E.IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E).1
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (R := Z.ringCatSheaf) E 1 :=
    Stacks.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme Z E
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := Z.ringCatSheaf) E :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E 1
  have hpair := ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae E).out 4 1).mp (inferInstance : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E)
  haveI : E.IsFinitePresentation := hpair.2
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance,
    VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree h E⟩

theorem isQuasicoherent_of_isInvertible' {Z : Scheme.{u}} [IsLocallyNoetherian Z] (E : Z.Modules)
    (hE : Stacks.SheafOfModules.IsInvertible Z.presheaf Z.ringCatIsSheaf E) :
    E.IsQuasicoherent := by
  haveI hI := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ E hE
  haveI hc : E.IsCoherent := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible Z E
  exact (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent E).1

theorem isFlatFamily_snd {X Y : Ob L} [IsProper X.hom] [IsProper Y.hom]
    (Q : LineBundle (X ⊗ Y)) : FibreBetti.IsFlatFamily (snd X Y).left Q.M := by
  haveI := isProper_snd_left (X := X) (Y := Y)
  haveI := isLocallyNoetherian_left_of_proper (Y := Y)
  haveI : IsProper (X ⊗ Y).hom := by
    rw [← Over.w (snd X Y)]; infer_instance
  haveI : IsLocallyNoetherian (X ⊗ Y).left := isLocallyNoetherian_left_of_proper (Y := X ⊗ Y)
  haveI : Flat (snd X Y).left := by rw [Over.snd_left]; infer_instance
  exact isFlatFamily_of_isInvertible (snd X Y).left Q.M Q.inv

theorem subsingleton_cohomologyK_pullback_of_isZero {X Y : Ob L}
    [IsProper X.hom] [IsProper Y.hom] (E : (X ⊗ Y).left.Modules) [E.IsQuasicoherent]
    (hfam : FibreBetti.IsFlatFamily (snd X Y).left E)
    (hR : ∀ i : ℤ, IsZero (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus i).obj E))
    (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK X.hom
      ((Scheme.Modules.pullback (sliceX Y y : X ⟶ X ⊗ Y).left).obj E) n) := by
  have hK := isZero_totalDirectImage_of_isZero_higher _ _ hR
  have h' := isZero_totalDirectImage_pullback (isPullback_sliceX (X := X) y) hfam hK
  haveI : ((Scheme.Modules.pullback (sliceX Y y : X ⟶ X ⊗ Y).left).obj E).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback _ _
  exact subsingleton_cohomologyK_of_isZero_totalDirectImage X.hom _ h' n

theorem subsingleton_fibre_of_higherDirectImage_isZero' {X Y : Ob L}
    [IsProper X.hom] [IsProper Y.hom] (Q : LineBundle (X ⊗ Y))
    (hR : ∀ n : ℕ, IsZero (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus (n : ℤ)).obj Q.M))
    (y : 𝟙_ (Ob L) ⟶ Y) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK X.hom (Q.pullback (sliceX Y y)).M n) := by
  have hR' : ∀ i : ℤ, IsZero (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus i).obj Q.M) := by
    intro i
    rcases lt_or_ge i 0 with hneg | hnn
    · exact Stacks.RightDerivedPlus.isZero_rightDerivedPlus_obj _ i hneg _
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      exact hR m
  haveI := isProper_snd_left (X := X) (Y := Y)
  haveI : IsProper (X ⊗ Y).hom := by
    rw [← Over.w (snd X Y)]; infer_instance
  haveI : IsLocallyNoetherian (X ⊗ Y).left := isLocallyNoetherian_left_of_proper (Y := X ⊗ Y)
  have hq := isQuasicoherent_of_isInvertible' Q.M Q.inv
  have hs := @subsingleton_cohomologyK_pullback_of_isZero L _ X Y _ _
    Q.M hq (isFlatFamily_snd Q) hR' y n
  let e := (modulePullbackIsoSchemePullback (sliceX Y y : X ⟶ X ⊗ Y).left).app
    (Q.M : (X ⊗ Y).left.Modules)
  let e2 := (ModuleCat.restrictScalars (Stacks.CechKunneth.structureRingHom X.hom)).mapIso
    (((SheafOfModules.evaluation X.left.ringCatSheaf (op ⊤)).rightDerived n).mapIso e)
  exact e2.toLinearEquiv.toEquiv.subsingleton

end KLOS.AV.L2

end
