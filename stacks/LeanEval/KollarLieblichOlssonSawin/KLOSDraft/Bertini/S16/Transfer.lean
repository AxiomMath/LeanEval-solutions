module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Open
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced

set_option maxSynthPendingDepth 3

/-!
# Geometric reducedness along open immersions

If `j : A ⟶ B` is an open immersion and `g : B ⟶ S` is geometrically reduced then so is `j ≫ g`.
Used to transfer geometric reducedness in section 16 of the Bertini chain.

## Main results
* `KLOS.Bertini.S16.geometricallyReduced_comp_isOpenImmersion` : the statement above.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
universe u
namespace KLOS.Bertini.S16

open CategoryTheory.Limits in
theorem geometricallyReduced_comp_isOpenImmersion {A B S : Scheme.{u}} (j : A ⟶ B)
    [IsOpenImmersion j] (g : B ⟶ S) [GeometricallyReduced g] : GeometricallyReduced (j ≫ g) := by
  refine ⟨fun K _ y Z fst snd hpb => ?_⟩
  have hlow := IsPullback.of_hasPullback g y
  let l : Z ⟶ pullback g y := pullback.lift (fst ≫ j) snd (by simpa [Category.assoc] using hpb.w)
  have hl_fst : l ≫ pullback.fst g y = fst ≫ j := pullback.lift_fst _ _ _
  have hl_snd : l ≫ pullback.snd g y = snd := pullback.lift_snd _ _ _
  have hup : IsPullback fst l j (pullback.fst g y) := by
    refine IsPullback.of_bot ?_ hl_fst.symm hlow
    rw [hl_snd]; exact hpb
  haveI : IsOpenImmersion l := MorphismProperty.of_isPullback hup inferInstance
  haveI : IsReduced (pullback g y) :=
    GeometricallyReduced.geometrically_isReduced y (pullback.fst g y) (pullback.snd g y) hlow
  exact isReduced_of_isOpenImmersion l

end KLOS.Bertini.S16
end
