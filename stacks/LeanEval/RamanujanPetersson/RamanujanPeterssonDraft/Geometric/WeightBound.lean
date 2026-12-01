module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.Setup
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.WeightBound.Main

set_option maxSynthPendingDepth 3

/-!
# Node G-WB: Weil II on `U` for a unitary representation

Deligne's curve bound `Stacks.EtaleCohomology.WeilIICurveBound` (Weil II 3.2.3; pointwise
`ι`-mixed of weight `≤ 0` + `ι`-realizable; `HasDeligneConclusions.isIotaRealizable` shows the
contragredient witness works when all eigenvalues have norm 1) at `i = 1`, `w = 0`. First extract
an unconditional proof of `WeilIICurveBound.{0}` (or `WeilIICurveBoundOpenAffineLine`) from the
proof of `LAdicSheaf.weightBound` (`Trace/WeilIIWeightBound.lean`, `WeilIIFinalAssembly*.lean`,
`WeilIIAssembly.lean`: `weilIICurveBoundOpenAffineLine_of_laumonInputs`). Fallback: `weightBound`
itself needs `HasDeligneConclusions` (companions); report if forced to it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Node G-WB.** -/
theorem jLine_weightBound_one (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (jLineHom p))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (ι : ℚ_[ℓ] →+* ℂ)
    (hunit : ∀ (y : closedPoints (jLine p)) (z : ℂ),
      (((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin r) ℚ_[ℓ]) :
        Matrix (Fin r) (Fin r) ℚ_[ℓ]).charpoly.map ι).IsRoot z → ‖z‖ = 1)
    [FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p))
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) 1)] (z : ℂ)
    (hz : (LinearMap.charpoly (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) 1).hom).map ι |>.IsRoot z) :
    ‖z‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) :=
  jLine_weightBound_one_aux ℓ hℓ j ρ hρ ι hunit z hz

end RamanujanPetersson
