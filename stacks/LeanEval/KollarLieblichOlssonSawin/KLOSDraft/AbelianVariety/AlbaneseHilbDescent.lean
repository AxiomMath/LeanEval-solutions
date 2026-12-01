module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseSymm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseQuotient
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

set_option maxSynthPendingDepth 3

/-!
# The sum map descends to the Hilbert scheme (node AV-E1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] [IsCurve k f]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {H : ℕ → Over (Spec (.of k))}
  (hH : ∀ d, Stacks.Hilbert.RepresentsHilbertFunctorOfRank (Over.mk f) (H d) d)

theorem isSeparated_of_hom {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k)) [IsSeparated g] :
    Z.IsSeparated := by
  have : IsSeparated (g ≫ terminal.from _) := inferInstance
  rw [Subsingleton.elim (g ≫ terminal.from _) (terminal.from Z)] at this
  exact ⟨this⟩

include σ hσ in
/-- **The sum map `Σᵢ φ(xᵢ)` descends from `Xᵈ` to `Hilb^d`.** -/
theorem exists_sum_descent (B : Over (Spec (.of k))) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety k B] (φ : Over.mk f ⟶ B) (d : ℕ)
    [IsIntegral (H d).left] [IsNormal (H d).left] :
    ∃ Φ : (H d).left ⟶ B.left,
      (Stacks.Hilbert.symmetricPowerMap hH d).left ≫ Φ = (sumHom f B φ d).left := by
  have : Smooth (Over.mk f).hom := inferInstanceAs (Smooth f)
  have : GeometricallyIrreducible (Over.mk f).hom := inferInstanceAs (GeometricallyIrreducible f)
  have : IsIntegral (fibrePower f d).left :=
    Stacks.Scheme.isIntegral_fibrePower (Over.mk f) d
  have : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  have : (fibrePower f d).left.IsSeparated := by
    have : IsProper (fibrePower f d).hom := isProper_fibrePower_hom (Over.mk f) d
    exact isSeparated_of_hom (fibrePower f d).hom
  have : B.left.IsSeparated := isSeparated_of_hom B.hom
  have hfin0 : Finite (Equiv.Perm (Fin d))ᵐᵒᵖ :=
    Finite.of_equiv (Equiv.Perm (Fin d)) MulOpposite.opEquiv
  have hfin : Finite (ULift.{u} (Equiv.Perm (Fin d))ᵐᵒᵖ) := Finite.of_equiv _ Equiv.ulift.symm
  have hfl : Stacks.Morphisms.IsFiniteLocallyFreeOfRank
      (Stacks.Hilbert.symmetricPowerMap hH d).left (Nat.factorial d) := inferInstance
  refine exists_comp_eq_of_galois_quotient (X := (fibrePower f d).left) (Y := (H d).left)
    (A := B.left) (Stacks.Hilbert.symmetricPowerMap hH d).left
    (Nat.factorial d) (ULift.{u} (Equiv.Perm (Fin d))ᵐᵒᵖ)
    (fibrePowerRhoU f d)
    (fun g => by rw [fibrePowerRhoU_apply]; exact fibrePowerRho_comp_symmetricPowerMap f hH d g.down)
    (fun g hg => ?_) ?_
    (sumHom f B φ d).left ?_
  · exact ULift.ext (fibrePowerRho_faithful f σ hσ d g.down (by
      rw [← fibrePowerRhoU_apply]; exact hg))
  · rw [Nat.card_congr Equiv.ulift, Nat.card_congr MulOpposite.opEquiv.symm, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  · intro g
    rw [fibrePowerRhoU_apply, fibrePowerRho_apply, ← Over.comp_left,
      fibrePowerPerm_comp_sumHom]

end KLOS.AV

end
