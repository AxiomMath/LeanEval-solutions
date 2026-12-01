module

public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ExtensionByZeroEqPushforward
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.GenPosConcentration
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.ArtinVanishing
public import LeanEval.Chowla.ChowlaDraft.Etale.Arrangement.Duality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineFiniteType
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.DenseOpenSmoothDuality

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Concentration of `H_c` of a general-position arrangement complement with a Kummer sheaf

`K` algebraically closed of characteristic `≠ 2`, `Λ = ℤ/ℓ` with `ℓ` an odd prime invertible in
`K`, `A` a general-position arrangement (`Arrangement/Basic.lean`), `U` the complement in `ℙ^t`
and `L` its quadratic Kummer sheaf.  **Theorem** (`GenPosArrangement.isZero_Hc_of_ne`):
`H^j_c(U, L) = 0` for `j ≠ t`.

Proof, split into the step lemmas below (each a sub-task):
1. `isZero_boundary_pushforward` (étale-local coordinates + Kummer local vanishing, SS21-K1):
   `i^* Rj_* L = 0` on the boundary, i.e. `j_! L ≅ Rj_* L`;
2. `Hc_iso_H`: hence `H^j_c(U, L) ≅ H^j(U, L)`;
3. `isZero_H_of_gt` (Artin vanishing, Stacks 0F0V): `H^j(U, L) = 0` for `j > t`;
4. `isZero_Hc_of_lt` (Poincaré duality mod `ℓ`, `L^∨ ≅ L`): `H^j_c(U, L) = 0` for `j < t`.

The version for an affine chart (hyperplane at infinity among the arrangement, `ℓ₀ = X₀`) is the
same theorem for the scheme `U`; the version for `ℙ^{t-1}` is the case `t-1` of the theorem.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

namespace ChowlaDraft

namespace GenPosArrangement

attribute [local instance] HasDerivedCategory.standard

variable {K : Type u} [Field K] {t r : ℕ} (A : GenPosArrangement K t r) (ℓ : ℕ)

variable {A ℓ}
variable [Fact ℓ.Prime] [IsAlgClosed K] (hℓ2 : ℓ ≠ 2) (hℓK : IsUnit (ℓ : K))
  {L : EtaleModules.{u, 0} (ZMod ℓ) A.U}
include hℓ2 hℓK

/-- **Step 4** (Poincaré duality mod `ℓ`, `isDualityPerfect_of_dense_open_of_smooth`):
`H^j_c(U, L) ≅ H^{2t-j}(U, L^∨)^∨` and `L^∨ ≅ L` (order two) give, with step 3,
`H^j_c(U, L) = 0` for `j < t`. -/
theorem isZero_Hc_of_lt (hL : A.IsKummerSheaf ℓ L) (jc : CompactificationOf (Over.mk A.toSpec))
    (j : ℤ) (hj : j < t) : IsZero (A.compactCohomology ℓ L jc j) :=
  isZero_Hc_of_subsingleton_ext ℓ hℓK A.toSpec t jc L hL.lisse j (by omega) fun q hq =>
    subsingleton_ext_of_gt ℓ L hL.lisse _ q (by omega)

/-- **Concentration theorem**: `H^j_c(U, L) = 0` for `j ≠ t`. -/
theorem isZero_Hc_of_ne (hL : A.IsKummerSheaf ℓ L) (jc : CompactificationOf (Over.mk A.toSpec))
    (j : ℤ) (hj : j ≠ t) : IsZero (A.compactCohomology ℓ L jc j) := by
  by_cases h : j < t
  · exact isZero_Hc_of_lt hℓ2 hℓK hL jc j h
  · have h : (t : ℤ) < j := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hj)
    obtain ⟨e⟩ := Hc_iso_H hℓ2 hℓK hL jc j
    exact IsZero.of_iso (isZero_H_of_gt L j h) e

end GenPosArrangement

end ChowlaDraft
