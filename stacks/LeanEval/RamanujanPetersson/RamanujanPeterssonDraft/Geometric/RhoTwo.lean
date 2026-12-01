module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.Lisse
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.Stalk
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.FibreCharpoly
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.LinearAlgebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.LisseRepresentation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveSheafBound

set_option maxSynthPendingDepth 3

/-!
# Node G-R2: the rank-two representation `R¹π_* ℚ_ℓ` of the `j`-line family

`E = projOf C → U` for the Weierstrass curve `C = [1, 0, 0, -36/(T-1728), -1/(T-1728)]` over
`jLineRing p` (`Δ = T²/(T-1728)³` a unit): proper (`isProper_projectionOf`) and smooth of relative
dimension one (`smoothOfRelativeDimension_projectionOf`), StacksDraft `Stacks/WeierstrassFamily*.lean`.
`R = LAdicSheaf.higherDirectImageShriek … 1` of the constant sheaf (`Trace/LAdicHigherDirectImageShriek*.lean`),
lisse (`isLisse_higherDirectImageShriek*`, Tag 0GLI), `ρ` from
`LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse`; the stalk Frobenius at `y` is the Frobenius on
`H¹(E_ȳ)` (`charpoly_rationalStalkFrobenius_higherDirectImageShriek`), whose charpoly is
`X² - a X + q` (fibre `= projOf (ofJ j_y)`; Weil-conjecture material for curves:
`H⁰ = 1`, `H² = q`, trace formula, `dim H¹ = 2`, Poincaré duality `det = q`; points of `projOf W` vs
`W.toAffine.Point`). Sub-blueprint `blueprint/G-R2.md`; this file is the assembly (R2-ASM).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Node G-R2.** -/
theorem exists_rhoTwo (hp5 : 5 ≤ p) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ∃ ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin 2) ℚ_[ℓ], Continuous ρ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ t : JPoint (p := p) N,
        ((ρ (jLineFrob t) : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly =
          Polynomial.X ^ 2 - C (traceFrob (WeierstrassCurve.ofJ t.1) : ℚ_[ℓ]) * Polynomial.X + C ((p : ℚ_[ℓ]) ^ N) := by
  haveI : Fact (ℓ ≠ p) := ⟨hℓ⟩
  by_cases hne : Nonempty (closedPoints (jLine p))
  swap
  · exact ⟨1, continuous_const, fun N _ t => (hne ⟨jLineClosed t⟩).elim⟩
  obtain ⟨y₀⟩ := hne
  obtain ⟨r, ρ, hρ, φ, ψ, M, h₁, h₂⟩ :=
    LAdicSheaf.exists_representationSheaf_isogeny_of_isLisse ℓ (B := jLineSite p) (X := jLineObj p)
      (x := jLineBase p) (F := jFamSheaf p ℓ) (isLisse_jFamSheaf p ℓ)
  have hcp : ∀ y : closedPoints (jLine p),
      (ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y)).val.charpoly =
        (jFibFrob ℓ y).charpoly := fun y =>
    (charpoly_rationalStalkFrobenius_representationSheaf_eq (jLineSite p) (jLineObj p) (jLineBase p)
      (jLineHom p) ρ hρ y).symm.trans
      ((LAdicSheaf.charpoly_rationalStalkEnd_of_isogeny (jLineSite p) (jLineObj p) ℓ φ ψ M h₁ h₂
        (Stacks.Frobenius.frobeniusPointHom (jLine p) y.1)).symm.trans
        (charpoly_rationalStalkFrobenius_jFamSheaf ℓ y))
  obtain rfl : r = 2 := by
    have h := congrArg Polynomial.natDegree (hcp y₀)
    rwa [Matrix.charpoly_natDegree_eq_dim, LinearMap.charpoly_natDegree, finrank_jFibH1,
      Fintype.card_fin] at h
  refine ⟨ρ, hρ, fun N hN t => ?_⟩
  rw [jLineFrob, map_pow, Units.val_pow_eq_pow_val,
    charpoly_pow_eq_of_charpoly_eq _ _ (hcp (jLineClosed t))]
  exact charpoly_jFibFrob_pow ℓ hN t

end RamanujanPetersson
