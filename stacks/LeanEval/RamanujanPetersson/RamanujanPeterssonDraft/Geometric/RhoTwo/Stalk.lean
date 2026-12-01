module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.Fibre
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.StalkConstant
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.RhoTwo.StalkIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly

set_option maxSynthPendingDepth 3

/-!
# Node R2-STALK: the stalk Frobenius of `R¹π_! ℤ_ℓ` is the Frobenius on `H¹` of the fibre

`LAdicSheaf.charpoly_rationalStalkFrobenius_higherDirectImageShriek`
(`Trace/LAdicHigherDirectImageShriekStalk.lean`), fed as in
`LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek` (same file) with
`lowerShriekConstructibilityInput` (`DerivedLowerShriek/ConstructibilityUnconditional.lean`, via
`LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput`) and
`LAdicSheaf.lerayFrobeniusComparison` (`Trace/LerayFrobeniusComparisonDischarge.lean`, via
`LAdicSheaf.exists_lowerShriekHomology_compactSupportSheafCohomology_iso`), with
`kbar = AlgebraicClosure κ(y)`. Then compare the fibre data: the inverse image of the constant
sheaf to the fibre is the constant sheaf (Frobenius-compatibly), and change the compactification
of the fibre to `ofProper` (`LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification`,
`Trace/CompactSupportCompactificationIndependence.lean`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
/-- **Node R2-STALK.** -/
theorem charpoly_rationalStalkFrobenius_jFamSheaf [Fact (ℓ ≠ p)] (y : closedPoints (jLine p)) :
    (LAdicSheaf.rationalStalkFrobenius (jLineSite p) (jLineObj p) ℓ (jFamSheaf p ℓ) y.1
        (finite_jRes y)).charpoly = (jFibFrob ℓ y).charpoly := by
  have hstalk := LAdicSheaf.higherDirectImageStalkInput_higherDirectImageShriek (jLineSite p) ℓ
    (lowerShriekConstructibilityInput (jLineSite p))
    (by
      intro U W _ _ g _ _ _ jg k _ _ fW _ _ _ jW kbar _ _ p' q' _ _ hcard
      exact LAdicSheaf.lerayFrobeniusComparison (jLineSite p) ℓ g jg fW jW kbar p' q' hcard)
  haveI : IsNoetherian (((jLineSite p).inclusion.map (jFamSiteHom p)).fiber y.1) :=
    isNoetherian_jFib y
  obtain ⟨jw, hjw⟩ := hstalk (ZMod p) (jFamObj p) (jLineObj p) (jFamSiteHom p)
    (jFamCompactification p) (jLineHom p) y (jFib_contains y) (AlgebraicClosure (jRes y)) p
    (residueDegree (jLineHom p) y.1) (card_jRes y)
  let ι : jFibObj y ⟶ jFamObj p := ObjectProperty.homMk ((jFamHom p).fiberι y.1)
  let e := inverseImageConstantSystemIso (jLineSite p) ℓ ι
  -- finite dimensionality along the isomorphism and the change of compactification
  haveI hC : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) (CompactificationOf.ofProper (jFibHom y)) (AlgebraicClosure (jRes y))
        (LAdicSheaf.constantSystem (jLineSite p) (jFibObj y) ℓ) ((1 : ℕ) : ℤ)) :=
    inferInstanceAs (FiniteDimensional ℚ_[ℓ] (jFibH1 ℓ y))
  haveI hP : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) (CompactificationOf.ofProper _) (AlgebraicClosure (jRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_iso (jLineSite p) ℓ (jFibObj y) (jFibHom y) _ (AlgebraicClosure (jRes y))
      e.symm ((1 : ℕ) : ℤ)
  haveI hJ : FiniteDimensional ℚ_[ℓ]
      (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jFibObj y) ℓ
        (jFibHom y) jw (AlgebraicClosure (jRes y))
        (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ)) ((1 : ℕ) : ℤ)) :=
    finiteDimensional_of_compactification (jLineSite p) ℓ (jFibObj y) (jFibHom y)
      (AlgebraicClosure (jRes y)) (CompactificationOf.ofProper (jFibHom y)) jw _ ((1 : ℕ) : ℤ)
  refine (@hjw (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ) 1 hJ).trans ?_
  have h2 := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_compactification
    (jLineSite p) ℓ (jFibHom y) (AlgebraicClosure (jRes y)) p (residueDegree (jLineHom p) y.1)
    (card_jRes y) jw (CompactificationOf.ofProper (jFibHom y))
    (LAdicSheaf.inverseImage ι (LAdicSheaf.constantSystem (jLineSite p) (jFamObj p) ℓ))
    ((1 : ℕ) : ℤ)
  have h3 := charpoly_frobenius_of_iso (jLineSite p) ℓ (jFibObj y) (jFibHom y)
    (CompactificationOf.ofProper (jFibHom y)) (AlgebraicClosure (jRes y)) p
    (residueDegree (jLineHom p) y.1) (card_jRes y) e ((1 : ℕ) : ℤ)
  exact (h2.trans h3 :)

end RamanujanPetersson
