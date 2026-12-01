module

public import Mathlib.LinearAlgebra.Trace
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Geometric.Setup
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicLFunction

set_option maxSynthPendingDepth 3

/-!
# Node G-TF1: the trace formula over `F_{p^N}`, closed-point form

`LAdicSheaf.finsum_trace_pow_eq_of_traceFormula` with `htr` discharged by `LAdicSheaf.traceFormula`
(template: `Weil/WeilDraft/.../Trace/TrivialRepresentationPointCount.lean`), then
`LAdicSheaf.finsum_trace_pow_eq_sum_range_three` and `trace_rationalStalkFrobenius_representationSheaf_pow`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- **Node G-TF1.** -/
theorem jLine_traceFormula_closed (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (j : CompactificationOf (Over.mk (jLineHom p))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (jLine p) (jLineBase p) →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ)
    (N : ℕ) (hN : 1 ≤ N) :
    ∑ᶠ (y : closedPoints (jLine p)) (_ : residueDegree (jLineHom p) y.1 ∣ N),
        (residueDegree (jLineHom p) y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y) : GL (Fin r) ℚ_[ℓ]) :
            Matrix (Fin r) (Fin r) ℚ_[ℓ]) ^ (N / residueDegree (jLineHom p) y.1)).trace =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _ ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (jLineSite p) (jLineObj p) ℓ
          (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
          (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) (i : ℤ)).hom ^ N) := by
  have : IsAlgClosed (AlgebraicClosure (ZMod p)) := AlgebraicClosure.isAlgClosed _
  have hconn : ConnectedSpace (jLineObj p).1 := connectedSpace_jLine p
  have key := fun (F : SmallEtale.LAdicSheaf (jLineSite p) (jLineObj p) ℓ) htr N hN =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (jLineSite p) (jLineObj p) ℓ (jLineHom p) j
      (AlgebraicClosure (ZMod p)) p 1 (jLine_card p) (by exact F) htr N hN
  have := key (LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) N (by omega)
  · have h3 := LAdicSheaf.finsum_trace_pow_eq_sum_range_three (jLineSite p) (jLineObj p) ℓ
      (jLineHom p) j (AlgebraicClosure (ZMod p)) p 1 (jLine_card p)
      (by exact LAdicSheaf.representationSheaf (jLineSite p) (jLineObj p) (jLineBase p) ρ hρ) N
    refine Eq.trans ?_ (this.trans h3)
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow (jLineSite p) (jLineObj p)
      (jLineBase p) (jLineHom p) ρ hρ y]
  · have hac : IsAlgClosure k' (AlgebraicClosure (ZMod p)) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ZMod p) k'⟩
    exact (LAdicSheaf.traceFormula (jLineSite p) (fieldExtensionScheme (jLineSite p) (jLineObj p) (jLineHom p) k') ℓ
      _ _ (AlgebraicClosure (ZMod p)) p q' hcard' hℓ _).2.2

end RamanujanPetersson
