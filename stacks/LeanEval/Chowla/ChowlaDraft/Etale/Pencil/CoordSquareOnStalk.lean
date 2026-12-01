module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnStalkAlt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalkwise bijectivity of `coordKummerMapOn`

The stalk of `coordKummerMapOn : j_!L → (π_{I*}Λ)⁻` (the comparison of the Kummer sheaf of `∏_{i∈I} x_i` with the
anti-invariant part of the pushforward along coordinatewise squaring) is an isomorphism at every geometric point of
the torus `D(∏_{i∈I} x_i)`. The proof (sign-torsor algebra in fibre coordinates) is in
`ChowlaDraft.Etale.Pencil.CoordSquareOnStalkAlt`; this file keeps the name used by `CoordSquareOnRetract`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft.Pencil

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The stalks of `coordKummerMapOn` are isomorphisms (2 invertible on the base, `ℓ` odd). -/
theorem isIso_stalk_coordKummerMapOn (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R))
    (x : GeometricPoint (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))) :
    IsIso ((smallEtaleStalkAb x.hom).map (coordKummerMapOn R r I ℓ hℓ2)) :=
  isIso_stalk_coordKummerMapOn' R r I ℓ hℓ2 h2 x

end ChowlaDraft.Pencil
