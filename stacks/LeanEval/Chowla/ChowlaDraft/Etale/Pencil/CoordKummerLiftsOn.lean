module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordKummerLifts
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnKummer

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Lifts of a geometric point along the `I`-Kummer cover

The `I`-analogue of `CoordKummerLifts.lean`: for `2` invertible, the lifts of a geometric point
`x` of the `I`-torus along `ρ : y² = ∏_I xᵢ` (`coordKummerCoverOn`) are exactly `y ≫ q` and
`y ≫ q ≫ σ`, for any lift `y` of `x` along squaring, and these two are distinct.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

open QuadraticCover

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))

/-- The deck involution of the cover `ρ : y² = ∏_I xᵢ` is an involution. -/
lemma coordKummerSigmaOn_comp_self :
    coordKummerSigmaOn R r I ≫ coordKummerSigmaOn R r I = 𝟙 _ :=
  coverSigma_comp_self

lemma isUnit_coordKummerGOn : IsUnit (coordKummerGOn R r I) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coordProdOn R r I))
    (coordProdOn R r I)

variable {R r I}

/-- `y ≫ q` is a lift of `x` along `ρ`, when `y` is a lift of `x` along squaring. -/
lemma coordKummerQOn_lift {Ω : Type u} [Field Ω]
    {x y : Spec (.of Ω) ⟶ Spec (.of (Localization.Away (coordProdOn R r I)))}
    (hy : y ≫ coordTorusSqHomOn R r I = x) :
    (y ≫ coordKummerQOn R r I) ≫ coordKummerCoverOn R r I = x := by
  rw [Category.assoc, ← coordKummerQOn_comp_cover, hy]

/-- **The two lifts along `ρ` (`I`-version).** For `2` invertible, a point `x` of the `I`-torus
over a field `Ω` with a lift `y` along squaring: the lifts of `x` along `ρ` are exactly `y ≫ q`
and `y ≫ q ≫ σ`. -/
theorem coordKummerOn_lifts_iff (h2 : IsUnit (2 : R)) {Ω : Type u} [Field Ω]
    {x y : Spec (.of Ω) ⟶ Spec (.of (Localization.Away (coordProdOn R r I)))}
    (hy : y ≫ coordTorusSqHomOn R r I = x)
    (w : Spec (.of Ω) ⟶ Spec (.of (QuadraticCover.Ring (coordKummerGOn R r I)))) :
    w ≫ coordKummerCoverOn R r I = x ↔
      w = y ≫ coordKummerQOn R r I ∨ w = y ≫ coordKummerQOn R r I ≫ coordKummerSigmaOn R r I := by
  have h2' : IsUnit (2 : Localization.Away (coordProdOn R r I)) := by
    have := h2.map (algebraMap R (Localization.Away (coordProdOn R r I)))
    rwa [map_ofNat] at this
  have e : x = (y ≫ coordKummerQOn R r I) ≫ coordKummerCoverOn R r I :=
    (coordKummerQOn_lift hy).symm
  rw [e, comp_cover_eq_iff h2', Category.assoc]

/-- The two lifts `y ≫ q` and `y ≫ q ≫ σ` are distinct. -/
theorem coordKummerOn_lifts_ne (h2 : IsUnit (2 : R)) {Ω : Type u} [Field Ω]
    (y : Spec (.of Ω) ⟶ Spec (.of (Localization.Away (coordProdOn R r I)))) :
    y ≫ coordKummerQOn R r I ≠ y ≫ coordKummerQOn R r I ≫ coordKummerSigmaOn R r I := by
  have h2' : IsUnit (2 : Localization.Away (coordProdOn R r I)) := by
    have := h2.map (algebraMap R (Localization.Away (coordProdOn R r I)))
    rwa [map_ofNat] at this
  rw [← Category.assoc]
  exact ne_comp_sigma h2' (isUnit_coordKummerGOn R r I) _

end ChowlaDraft.Pencil
