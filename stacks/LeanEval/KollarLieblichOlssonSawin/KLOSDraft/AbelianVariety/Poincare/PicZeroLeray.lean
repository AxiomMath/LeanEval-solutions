module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroSlices
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroRowEdge
public import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.Edge
public import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.GlobalSectionsGeneration

set_option maxSynthPendingDepth 3

/-!
# L2, step 3: Leray collapse for a module with zero-dimensional higher direct images

`p₂ : X × Y ⟶ Y` is flat, so `p₂_*` preserves injectives and `Γ(Y, p₂_* -) = Γ(X × Y, -)`.
If `Hⁿ(X × Y, Q) = 0` for all `n` and every `Rⁿp₂_*Q` is coherent with zero-dimensional support,
then every `Rⁿp₂_*Q` is zero: the first nonzero `Rʳp₂_*Q` has `Γ(Y, Rʳ) = E₂^{0,r}` surviving to
`Hʳ(X × Y, Q)` (`RowEdge.isZero_rightDerived_zero_of_row`), and a coherent module with
zero-dimensional support and no global sections is zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

namespace L2

attribute [local instance 10000] HasDerivedCategory.standard

theorem isZero_higherDirectImage_of_total {X Y : Ob L} [IsProper X.hom]
    [IsProper Y.hom] (Q : LineBundle (X ⊗ Y))
    (hcoh : ∀ n : ℕ, (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus (n : ℤ)).obj Q.M).IsCoherent)
    (hsupp : ∀ n : ℕ, topologicalKrullDim (SheafOfModules.supp
      (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus (n : ℤ)).obj Q.M)) ≤ 0)
    (htot : ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK (X ⊗ Y).hom Q.M n))
    (n : ℕ) : IsZero (((Scheme.Modules.pushforward (snd X Y).left).rightDerivedPlus (n : ℤ)).obj Q.M) := by
  haveI : IsProper Y.hom := inferInstance
  set p := (snd X Y).left with hp
  have hflat : Flat p := by
    rw [hp, Over.snd_left]
    infer_instance
  have hinj := Stacks.KunnethLowDegree.preservesInjectiveObjects_pushforward p
  have hlex := Stacks.KunnethLowDegree.preservesFiniteLimits_pushforward p
  have hIY : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have habut : ∀ n, IsZero ((((Scheme.Modules.pushforward p) ⋙ moduleGlobalSections Y.left).rightDerived n).obj Q.M) := by
    intro n
    have h1 : IsZero ((((moduleGlobalSections (X ⊗ Y).left).rightDerived n ⋙
        ModuleCat.restrictScalars p.appTop.hom).obj Q.M)) := by
      have := htot n
      haveI : Subsingleton ↑(((moduleGlobalSections (X ⊗ Y).left).rightDerived n ⋙
        ModuleCat.restrictScalars p.appTop.hom).obj Q.M) := ⟨fun a b => this.elim a b⟩
      exact ModuleCat.isZero_of_subsingleton _
    exact h1.of_iso ((Stacks.KunnethLowDegree.rightDerivedPushforwardCompIso p n).app Q.M).symm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨M, ⟨e⟩, hM⟩ := RowEdge.isZero_rightDerived_zero_of_row (Scheme.Modules.pushforward p)
      (moduleGlobalSections Y.left) Q.M n
      (fun m hm => (Stacks.DerivedIndexing.isZero_rightDerived_obj_iff _ m _).2 (ih m hm)) (habut n)
    have h0 : IsZero (((moduleGlobalSections Y.left).rightDerived 0).obj
        (((Scheme.Modules.pushforward p).rightDerivedPlus (n : ℤ)).obj Q.M)) :=
      hM.of_iso (((moduleGlobalSections Y.left).rightDerived 0).mapIso
        (e ≪≫ (Stacks.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward p) n).app Q.M)).symm
    refine isZero_of_isZero_cohomologyOverField_zero_of_supp_dim_le_zero Y.hom (hcoh n) (hsupp n) ?_
    have := ModuleCat.subsingleton_of_isZero h0
    haveI : Subsingleton ↑(cohomologyOverField L Y.hom
        (((Scheme.Modules.pushforward p).rightDerivedPlus (n : ℤ)).obj Q.M) 0) := ⟨fun a b => this.elim a b⟩
    exact ModuleCat.isZero_of_subsingleton _

end L2

end KLOS.AV

end
