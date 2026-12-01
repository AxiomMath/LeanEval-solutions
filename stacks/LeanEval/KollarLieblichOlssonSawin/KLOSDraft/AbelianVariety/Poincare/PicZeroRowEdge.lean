module

public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeEdge

set_option maxSynthPendingDepth 3

/-!
# The bottom nonvanishing row of a composite derived functor (Grothendieck spectral sequence)

Generalises `Stacks.CompositeDegreeVanishing.isZero_rightDerived_obj_map_of_isZero` from row `0`
to the first nonzero row `r`: if `R^q F (X) = 0` for `q < r` and `R^r (G ∘ F) (X) = 0` then
`G (R^r F (X)) = 0` (`E₂^{0,r}` survives to the abutment).  No spectral sequence is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace KLOS.AV.RowEdge

open Stacks.CompositeDegreeVanishing

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
  Stacks.DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus

variable {A B E : Type*} [Category A] [Category B] [Category E]
  [Abelian A] [Abelian B] [Abelian E] [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ E) [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]

theorem isZero_rightDerived_zero_of_row (X : A) (r : ℕ)
    (hlow : ∀ q : ℕ, q < r → IsZero ((F.rightDerived q).obj X))
    (hc : IsZero (((F ⋙ G).rightDerived r).obj X)) :
    ∃ M : B, Nonempty (M ≅ (F.rightDerived r).obj X) ∧ IsZero ((G.rightDerived 0).obj M) := by
  let t : CategoryTheory.Triangulated.TStructure (DerivedCategory.Plus B) :=
    DerivedCategory.Plus.TStructure.t
  let K := F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  have hK0 : K.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj F _ 0
  have hKr : K.IsGE (r : ℤ) := by
    refine (DerivedCategory.Plus.isGE_ι_obj_iff K r).1 ((DerivedCategory.isGE_iff _ _).2 fun i hi => ?_)
    rcases lt_or_ge i 0 with hneg | hnn
    · exact DerivedCategory.Plus.isZero_homology_of_isGE K 0 i hneg
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hnn
      exact (hlow n (by exact_mod_cast hi)).of_iso ((Stacks.DerivedIndexing.rightDerivedIso F n).app X).symm
  let Gd := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  have hGE : ∀ (L : DerivedCategory.Plus B) (a : ℤ), L.IsGE a → (Gd.obj L).IsGE a := by
    intro L a hL
    have := Functor.isGE_rightDerivedFunctorPlus_obj G L a
    show (DerivedCategory.Plus.ι.obj (G.rightDerivedFunctorPlus.obj L)).IsGE a
    infer_instance
  let T := (t.triangleLEGE (r : ℤ) (r + 1) rfl).obj K
  have hT : T ∈ distTriang (DerivedCategory.Plus B) := t.triangleLEGE_distinguished r (r + 1) rfl K
  have h₂ : IsZero ((DerivedCategory.homologyFunctor E r).obj (Gd.obj T.obj₂)) := by
    have h₀' := (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff (F ⋙ G) r X).1 hc
    exact h₀'.of_iso ((DerivedCategory.homologyFunctor E r).mapIso
      (DerivedCategory.Plus.ι.mapIso ((Stacks.DerivedIndexing.rightDerivedPlusCompIso F G).app
        ((DerivedCategory.Plus.singleFunctor A 0).obj X)))).symm
  have h₃ : IsZero ((DerivedCategory.homologyFunctor E ((r : ℤ) - 1)).obj (Gd.obj T.obj₃)) := by
    have hT3 : T.obj₃.IsGE ((r : ℤ) + 1) := by
      show ((t.truncGE ((r : ℤ) + 1)).obj K).IsGE _
      infer_instance
    have := hGE _ _ hT3
    exact (Gd.obj T.obj₃).isZero_of_isGE ((r : ℤ) + 1) ((r : ℤ) - 1) (by omega)
  have h₁ : IsZero ((DerivedCategory.homologyFunctor E r).obj (Gd.obj T.obj₁)) :=
    (DerivedCategory.HomologySequence.exact₁ (Gd.mapTriangle.obj T)
      (Gd.map_distinguished T hT) ((r : ℤ) - 1) r (by omega)).isZero_X₂
      (h₃.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  have hT1GE : T.obj₁.IsGE (r : ℤ) := by
    show ((t.truncLE (r : ℤ)).obj K).IsGE _
    infer_instance
  have hT1LE : T.obj₁.IsLE (r : ℤ) := by
    show ((t.truncLE (r : ℤ)).obj K).IsLE _
    infer_instance
  obtain ⟨M, ⟨e⟩⟩ := Stacks.BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj
    T.obj₁ (r : ℤ)
  refine ⟨M, ⟨?_⟩, ?_⟩
  · exact (((DerivedCategory.Plus.homologyFunctor B r).mapIso e ≪≫
      (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := B) (r : ℤ)).app M).symm ≪≫
      @asIso _ _ _ _ ((DerivedCategory.Plus.homologyFunctor B r).map ((t.truncLEι (r : ℤ)).app K))
        (Stacks.BoundedCohomologicalDimension.isIso_plus_homologyMap_truncLEι K r r le_rfl) ≪≫
      ((Stacks.DerivedIndexing.rightDerivedIso F r).app X).symm)
  · have h1' : IsZero ((DerivedCategory.homologyFunctor E r).obj (DerivedCategory.Plus.ι.obj
        (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor B r).obj M)))) :=
      h₁.of_iso ((DerivedCategory.homologyFunctor E r).mapIso (Gd.mapIso e)).symm
    have h2 := (isZero_homology_rightDerivedFunctorPlus_single_iff G M r r).1 h1'
    rw [sub_self] at h2
    exact (Stacks.DerivedIndexing.isZero_rightDerivedPlus_obj_iff G (m := 0) (n := 0) rfl M).1 h2

end KLOS.AV.RowEdge

end
