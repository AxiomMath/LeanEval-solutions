module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Setup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Representation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.PointSum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF (S2): the trace formula over `𝔽_{p^N}` for `ℱ_ρ` on `X'`

* `traceFormula_closed` (template: RamanujanPetersson `Geometric/TraceFormulaClosed.lean`):
  `Σ_{deg y ∣ N} deg y · Tr(ρ(F_y)^{N/deg y}) = Σ_i (-1)^i Tr(F^N | H^i_c(X'_k̄, ℱ_ρ))`;
* `pointSum_eq_kummerSum` (elementary): the point sum is `kummerSum cs N`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- The compactly supported Frobenius `F_i` on `H^i_c(X'_{k̄}, ℱ_ρ)`, `k̄ = \bar{𝔽_p}`. -/
abbrev frobH (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ) :=
  LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (xSite p) (xObj p) ℓ
    (arrangementStructure (ZMod p)) (xComp p) (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p)
    (LAdicSheaf.representationSheaf (xSite p) (xObj p) (xBase p) ρ hρ) i

/-- **(S2a)** the trace formula for `(F_X)^N`, closed-point form. -/
theorem traceFormula_closed (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ᶠ (y : closedPoints (arrangementScheme (ZMod p)))
        (_ : residueDegree (arrangementStructure (ZMod p)) y.1 ∣ N),
        (residueDegree (arrangementStructure (ZMod p)) y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
            GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) ^
              (N / residueDegree (arrangementStructure (ZMod p)) y.1)).trace =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ] _ ((frobH ℓ ρ hρ i).hom ^ N) := by
  have : IsAlgClosed (AlgebraicClosure (ZMod p)) := AlgebraicClosure.isAlgClosed _
  have hconn : ConnectedSpace (xObj p).obj := inferInstanceAs
      (ConnectedSpace (arrangementScheme (ZMod p)))
  have key := fun (F : SmallEtale.LAdicSheaf (xSite p) (xObj p) ℓ) htr N hN =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (xSite p) (xObj p) ℓ
      (arrangementStructure (ZMod p)) (xComp p)
      (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) (by exact F) htr N hN
  have := key (LAdicSheaf.representationSheaf (xSite p) (xObj p) (xBase p) ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) N (by omega)
  · refine Eq.trans ?_ this
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow (xSite p) (xObj p)
      (xBase p) (arrangementStructure (ZMod p)) ρ hρ y]
  · have hac : IsAlgClosure k' (AlgebraicClosure (ZMod p)) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ZMod p) k'⟩
    exact (LAdicSheaf.traceFormula (xSite p)
      (fieldExtensionScheme (xSite p) (xObj p) (arrangementStructure (ZMod p)) k') ℓ
      _ _ (AlgebraicClosure (ZMod p)) p q' hcard' hℓ _).2.2

/-- **(S2b)** (elementary, sorried) The closed-point sum of the trace formula is the Kummer sum over
`X'(𝔽_{p^N})`: if `a y ∈ ℚ_ℓ` has `ι (a y) = ∏_i cs_i(Nm u_i(y))` (`frobValue`), then
`ι (Σ_{deg y ∣ N} deg y · (a y)^{N/deg y}) = kummerSum cs N`.

Proof: a closed point `y` of degree `d ∣ N` has exactly `d` residue-field embeddings `k(y) ↪
𝔽_{p^N}`, i.e. `d` points `x ∈ X'(𝔽_{p^N})` over it (Frobenius orbit); at such `x`, `u_i(x) ∈
𝔽_{p^N}` and
`Nm_{𝔽_{p^N}/𝔽_p} u_i(x) = (Nm_{k(y)/𝔽_p} u_i(y))^{N/d}`; and `Σ_x` over `X'(𝔽_{p^N})`
equals the sum over all `(r,w)` since the characters vanish at `0`
(`arrangementClosedPointsDegreeOneEquiv`, `PointCount.lean`). -/
theorem pointSum_eq_kummerSum (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    (cs : Fin 5 → MulChar (ZMod p) ℂ) (a : closedPoints (arrangementScheme (ZMod p)) → ℚ_[ℓ])
    (ha : ∀ y, ι (a y) = frobValue cs y) (N : ℕ) (hN : 1 ≤ N) :
    ι (∑ᶠ (y : closedPoints (arrangementScheme (ZMod p)))
        (_ : residueDegree (arrangementStructure (ZMod p)) y.1 ∣ N),
        (residueDegree (arrangementStructure (ZMod p)) y.1 : ℚ_[ℓ]) *
          a y ^ (N / residueDegree (arrangementStructure (ZMod p)) y.1)) =
      Assembly.kummerSum cs N :=
  pointSum_eq_kummerSum' ℓ ι cs a ha N hN

/-- The trace of the `m`-th power of a `1 × 1` matrix. -/
theorem trace_pow_fin_one {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) (m : ℕ) :
    (M ^ m).trace = (M 0 0) ^ m := by
  have : ∀ m : ℕ, (M ^ m) 0 0 = (M 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]
  simp [Matrix.trace, this]

end DirichletWeylBound.CharSum.Sheaf
