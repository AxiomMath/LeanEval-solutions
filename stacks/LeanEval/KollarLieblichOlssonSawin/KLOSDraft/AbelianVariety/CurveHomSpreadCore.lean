module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadStageEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadStageFull

set_option maxSynthPendingDepth 3

/-!
# Spreading out a homomorphism from the generic point (node C2c)

`spread_core`: a homomorphism `lamF : Alb_F ⟶ 𝒥_F` from the constant abelian variety to the generic
fibre of an abelian scheme `𝒥/Spec A` comes from a homomorphism `lam : Alb_{A_f} ⟶ 𝒥_f`, in the
sense that `lam` restricts to `lamF` (compared after composing with the projections to `𝒥`).
Pass 1 (`exists_stage_spread`) spreads out the morphism (Stacks 0EY1, fullness); pass 2
(`exists_monHom_stage`) spreads out the homomorphism property (faithfulness).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.Spread

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]
  [IsNoetherianRing A]

/-- **The spreading statement.** -/
theorem spread_core (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    [IsAbelianVariety k Alb] (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J)
    [IsMonHom lamF] :
    ∃ (f : A) (hf : f ≠ 0) (lam : (baseChangeFun k (Localization.Away f)).obj Alb ⟶ Jloc f J)
      (_ : IsMonHom lam),
      iota Alb f hf ≫ lam.left ≫ fstLoc f J = lamF.left ≫ genFst J := by
  obtain ⟨t, ht, u, hu⟩ := exists_stage_spread J Alb lamF
  exact @exists_monHom_stage _ _ _ _ _ _ _ J _ _ _ Alb _ _ _ lamF (by assumption) t ht u hu

end KLOS.Descent.Spread

end
