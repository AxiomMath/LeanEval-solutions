module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafEAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.CurveDescent

set_option maxSynthPendingDepth 3

/-!
# Step E: geometric connectedness and global functions

If the reduced subscheme `W` of a proper `K`-scheme `Y` is geometrically connected, then
evaluation of global functions at a `K`-rational point of `W` is bijective (Stacks 0BUG). Also
records lifting through `redSub` for morphisms from reduced schemes.

## Main results
* `KLOS.Link.Res.exists_lift_redSub` : a morphism from a reduced scheme with image in `W` lifts
  to `redSub W`.
* `KLOS.Link.Res.gammaK_of_geomConn` : evaluation `Γ(redSub W) → κ(w)` is bijective at rational
  points of a geometrically connected `W`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Link.Res

variable {X : Scheme.{u}}

theorem exists_lift_redSub {Y : Scheme.{u}} [IsReduced Y] (j : Y ⟶ X) {W : Set X}
    (h : Set.range j ⊆ W) : ∃ j' : Y ⟶ redSub W, j' ≫ redSubι W = j := by
  have hker : (redSubι W).ker ≤ j.ker := by
    show (redIdeal W).subschemeι.ker ≤ j.ker
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    unfold redIdeal
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro x hx
    rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact closure_mono h (by simpa using hx)
  exact ⟨IsClosedImmersion.lift (redSubι W) j hker, IsClosedImmersion.lift_fac _ _ _⟩

instance isReduced_redSub' (Z : Set X) : IsReduced (redSub Z) :=
  inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal _).subscheme)

/-- If the reduced subscheme `W ⊂ Y` of a proper `K`-scheme is geometrically connected, then
evaluation of global functions at any `K`-rational point of `W` is bijective (Stacks 0BUG). -/
theorem gammaK_of_geomConn {K : Type u} [Field K] [CharZero K] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of K)) [IsProper g] (W : Set Y)
    (hconn : GeometricallyConnected (redSubι W ≫ g))
    (σ : Spec (.of K) ⟶ Y) (hσ : σ ≫ g = 𝟙 _) (hrange : Set.range σ ⊆ W) :
    ∀ w : redSub W, redSubι W w ∈ Set.range σ →
      Function.Bijective ((redSub W).Γevaluation w) := by
  intro w hw
  haveI : IsProper (redSubι W ≫ g) := by
    haveI : IsClosedImmersion (redSubι W) := inferInstanceAs (IsClosedImmersion (redIdeal W).subschemeι)
    infer_instance
  haveI : GeometricallyReduced (redSubι W ≫ g) := inferInstance
  obtain ⟨σ', hσ'⟩ := exists_lift_redSub σ hrange
  haveI : IsClosedImmersion (redSubι W) := inferInstanceAs (IsClosedImmersion (redIdeal W).subschemeι)
  refine gammaEval_bijective_of_section (redSubι W ≫ g) σ' (by rw [← Category.assoc, hσ', hσ]) w ?_
  obtain ⟨x, hx⟩ := hw
  refine ⟨x, ?_⟩
  apply (redSubι W).isClosedEmbedding.injective
  rw [← hx, ← hσ']; rfl

end KLOS.Link.Res

end
