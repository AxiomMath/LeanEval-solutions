module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.BaseChangeConstStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnKummer

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalk of `coordBaseChangeInvOn` in fibre coordinates

The `I`-analogue of `stalk_coordBaseChangeInv_comp_fibreComp` (split off from
`BaseChangeConstStalk.lean` to avoid an import cycle with `CoordSquareRetract.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite

universe u

namespace ChowlaDraft.Pencil

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section SpecializationsOn

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ)

/-- **Stalk of `coordBaseChangeInvOn`** in fibre coordinates, for the cartesian square over `π_I`. -/
theorem stalk_coordBaseChangeInvOn_comp_fibreComp
    {x' : Spec (.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))}
    (y' : Spec (.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))
    (hx : y' ≫ coordTorusSqHomOn R r I = x')
    (hy : (y' ≫ coordTorusJOn R r I) ≫ coordSquareOn R r I = x' ≫ coordTorusJOn R r I) :
    (smallEtaleStalkAb x').map (coordBaseChangeInvOn R r I ℓ) ≫
      (smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x').hom.app
        ((smallEtalePushforwardAb (coordSquareOn R r I)).obj
          (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) ≫
      fibreComp (coordSquareOn R r I) (y' ≫ coordTorusJOn R r I) hy
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) =
    fibreComp (coordTorusSqHomOn R r I) y' hx
        (constAb (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) (zmodAb ℓ)) ≫
      (constStalkIso y' (zmodAb ℓ)).hom ≫
        (constStalkIso (y' ≫ coordTorusJOn R r I) (zmodAb ℓ)).inv := by
  haveI : IsFinite (coordSquareOn R r I) := isFinite_coordSquareOn R r I
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite (coordTorusJOn R r I) (coordSquareOn R r I)
    (coordTorusSqHomOn R r I) (coordTorusJOn R r I) (coordKummerOn_isPullback R r I)
  unfold coordBaseChangeInvOn coordBaseChangeOn
  exact stalk_baseChangeConstInv_comp_fibreComp (coordTorusJOn R r I) (coordSquareOn R r I)
    (coordTorusSqHomOn R r I) (coordTorusJOn R r I) (coordKummerOn_isPullback R r I).w
    (zmodAb ℓ) y' hx hy

end SpecializationsOn

end ChowlaDraft.Pencil
