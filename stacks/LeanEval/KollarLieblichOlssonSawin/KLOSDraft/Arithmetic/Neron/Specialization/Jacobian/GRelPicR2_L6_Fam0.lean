module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GFieldAJBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.CurveAJPointed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Descent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L6_Pic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: Picard-group plumbing for the fibres `T_ψ`

* `baseFibreMap` is functorial (`baseFibreMap_comp`, `baseFibreMap_congr`);
* the square `T_{ψ'} → T_ψ` over `Spec ρ` is a pullback, hence degree-zero classes pull back to
  degree-zero classes (`pullback_mem_picDegZero`);
* the three EXTERNAL facts about `Pic(T_ψ)` used by `modelAJ_of_poincare` (field extension is
  injective on `Pic`; Galois descent of invariant classes when `T_ψ` is pointed; vertical
  compatibility over a finite étale cover).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.L6

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U)

theorem ringFibreMap_comp {R L M : Type u} [CommRing R] [Field L] [Field M]
    (φ : Ab →+* R) (t : R →+* L) (ι : L →+* M) :
    baseFibreMap c π ι (show ι.comp (t.comp φ) = (ι.comp t).comp φ from rfl) ≫ ringFibreMap c π φ t =
      ringFibreMap c π φ (ι.comp t) := by
  unfold baseFibreMap ringFibreMap baseFibre
  apply pullback.hom_ext
  · simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id,
      pullback.lift_fst_assoc]
  · simp only [pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id,
      pullback.lift_snd_assoc, ← Spec.map_comp]
    rfl

end KLOS.Neron.Spec.G.R2.L6

end
