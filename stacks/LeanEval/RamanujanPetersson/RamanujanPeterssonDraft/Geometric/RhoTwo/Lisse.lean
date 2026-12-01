module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.Family
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.LisseGeneric
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.LisseConstant

set_option maxSynthPendingDepth 3

/-!
# Node R2-LISSE: `R¹π_! ℤ_ℓ` is lisse

`LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero` (StacksDraft
`Trace/LowerShriekLocallyConstantClosure.lean`) reduces to: every `Rˢ π_!` of the level zero of
the flat model of the constant sheaf is locally constant of finite type. With the trivial
compactification of the proper `π`, `Rˢ π_! = Rˢ π_*`; the level zero is (isomorphic to) the
constant sheaf `ℤ/ℓ`; then Tag 0GLI (`isFiniteTypeLocallyConstantModuleSheaf_rightDerived_of_smooth_of_isProper`,
`EtaleCohomology/SmoothProperHigherDirectImageLocallyConstant.lean`) or
`isFiniteTypeLocallyConstant_rightDerivedConstantUnit_of_isUnit` / its
`..._homology_derivedDirectImage_inverseImage_unitSheaf` form
(`EtaleCohomology/Duality/ProperCurveHigherDirectImageLisse.lean`, smooth proper curves, `ℓ` invertible).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Node R2-LISSE.** -/
theorem isLisse_jFamSheaf [Fact (ℓ ≠ p)] : (jFamSheaf p ℓ).IsLisse := by
  unfold jFamSheaf
  refine LAdicSheaf.isLisse_higherDirectImageShriek_of_levelZero _ _ _ _ _ (fun s => ?_) 1
  haveI : Smooth ((jLineSite p).inclusion.map (jFamSiteHom p)) :=
    SmoothOfRelativeDimension.smooth 1 (jFamHom p)
  refine isFiniteTypeLocallyConstant_lowerShriekHomology_ofProper _ ℤ_[ℓ] _ ?_ ?_ s
  · exact isFiniteTypeLocallyConstant_padicTower_torsionFreeModel_of_levels (B := jLineSite p)
      (X := jFamObj p) (ℓ := ℓ) _
      (fun m => isFiniteLocallyConstant_level_constantSystem (B := jLineSite p)
        (X := jFamObj p) (ℓ := ℓ) m) _ 0
  · intro x
    refine ⟨ℓ, (Fact.out : ℓ.Prime).pos, Or.inr ?_, fun a => stalk_nsmul_eq_zero _ ℓ ?_ x a⟩
    · rw [ringChar_residueField_of_hom p
        ((jFamHom p) ≫ jLineHom p) x]
      exact (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).2
        (Fact.out : ℓ ≠ p)
    · simpa using LAdicSheaf.padicTower_annihilated (jLineSite p) (jFamObj p) ℓ _ 0

end RamanujanPetersson
