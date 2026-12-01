module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.CurveSheaf.PointSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.AdicPrime
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.EulerFromCounts
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicTraceFormulaPow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafTracePow
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIFinalAssembly

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Curve Kummer sheaf: the trace formula over `𝔽_{p^N}` and the exponential polynomial

Curve transposition of `Sheaf/TraceFormula.lean`, `Sheaf/Cohomology.lean`, `Sheaf/Main.lean`
(template: `RamanujanPeterssonGeneral.base_traceFormula_closed`): for the Kummer sheaf `ℱ_ρ` of a
triple
`cs` on `C°_x` over `k = 𝔽_{p^N}`, `curveSum cs x φ n = Σ_{i=0}^{2} (-1)^i Tr(F_i^n |
H^i_c(C°_{x,k̄}, ℱ_ρ))`, with `F_i` invertible; hence `curveSum` is an exponential polynomial with
nonzero bases.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Curve

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N]

/-- A `Fintype` structure on `𝔽_{p^N}`. -/
@[instance_reducible] def fintypeGF (p N : ℕ) [Fact p.Prime] : Fintype (GaloisField p N) :=
    Fintype.ofFinite _

attribute [local instance] fintypeGF

variable (x : GaloisField p N)

/-- The compactly supported Frobenius `F_i` on `H^i_c(C°_{x,k̄}, ℱ_ρ)`, `k̄ = \bar{𝔽_{p^N}}`. -/
abbrev frobH (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ) :=
  LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (curveSite x) (curveObj x) ℓ
    (curveHom x) (curveComp x) (AlgebraicClosure (GaloisField p N)) p N card_galoisField_eq
    (LAdicSheaf.representationSheaf (curveSite x) (curveObj x) (curveBase x) ρ hρ) i

/-- `H^i_c(C°_{x,k̄}, ℱ_ρ)`. -/
abbrev cohH (ℓ : ℕ) [Fact ℓ.Prime]
    (ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (curveSite x) (curveObj x) ℓ
    (curveHom x) (curveComp x) (AlgebraicClosure (GaloisField p N))
    (LAdicSheaf.representationSheaf (curveSite x) (curveObj x) (curveBase x) ρ hρ) i

variable {x}

/-- **The trace formula** for `(F_{C°})^n`, closed-point form (curve: `i ∈ {0,1,2}`). -/
theorem traceFormula_closed (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ])
    (hρ : Continuous ρ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ᶠ (y : closedPoints (curveScheme x)) (_ : residueDegree (curveHom x) y.1 ∣ n),
        (residueDegree (curveHom x) y.1 : ℚ_[ℓ]) *
          (((ρ (geometricFrobeniusFamily (curveHom x) (curveBase x) y) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) ^ (n / residueDegree (curveHom x) y.1)).trace =
      ∑ i ∈ Finset.range 3, (-1 : ℚ_[ℓ]) ^ i *
        LinearMap.trace ℚ_[ℓ] _ ((frobH x ℓ ρ hρ (i : ℤ)).hom ^ n) := by
  have : IsAlgClosed (AlgebraicClosure (GaloisField p N)) := AlgebraicClosure.isAlgClosed _
  have hconn : ConnectedSpace (curveObj x).1 := inferInstanceAs (ConnectedSpace (curveScheme x))
  have key := fun (F : SmallEtale.LAdicSheaf (curveSite x) (curveObj x) ℓ) htr n hn =>
    LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (curveSite x) (curveObj x) ℓ
      (curveHom x) (curveComp x) (AlgebraicClosure (GaloisField p N)) p N
      card_galoisField_eq (by exact F) htr n hn
  have := key (LAdicSheaf.representationSheaf (curveSite x) (curveObj x) (curveBase x) ρ hρ)
    (fun k' _ _ _ _ _ _ _ _ q' hcard' => ?_) n (by omega)
  · have h3 := LAdicSheaf.finsum_trace_pow_eq_sum_range_three (curveSite x) (curveObj x) ℓ
      (curveHom x) (curveComp x) (AlgebraicClosure (GaloisField p N)) p N card_galoisField_eq
      (by exact LAdicSheaf.representationSheaf (curveSite x) (curveObj x) (curveBase x) ρ hρ) n
    refine Eq.trans ?_ (this.trans h3)
    refine finsum_congr fun y => finsum_congr fun _ => ?_
    rw [trace_rationalStalkFrobenius_representationSheaf_pow (curveSite x) (curveObj x)
      (curveBase x) (curveHom x) ρ hρ y]
  · have hac : IsAlgClosure k' (AlgebraicClosure (GaloisField p N)) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := GaloisField p N) k'⟩
    exact (LAdicSheaf.traceFormula (curveSite x)
      (fieldExtensionScheme (curveSite x) (curveObj x) (curveHom x) k') ℓ
      _ _ (AlgebraicClosure (GaloisField p N)) p q' hcard' hℓ _).2.2

/-- The trace of the `m`-th power of a `1 × 1` matrix. -/
theorem trace_pow_fin_one {R : Type*} [CommRing R] (M : Matrix (Fin 1) (Fin 1) R) (m : ℕ) :
    (M ^ m).trace = (M 0 0) ^ m := by
  have : ∀ m : ℕ, (M ^ m) 0 0 = (M 0 0) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]
  simp [Matrix.trace, this]

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ])
  (hρ : Continuous ρ)

/-- `H^i_c` is finite dimensional. -/
theorem finiteDim_cohH (hℓ : ℓ ≠ p) (i : ℤ) : FiniteDimensional ℚ_[ℓ] (cohH x ℓ ρ hρ i) :=
  LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology (curveSite x) ℓ
    (AlgebraicClosure (GaloisField p N)) p N card_galoisField_eq hℓ (curveObj x) (curveHom x)
    (curveComp x) _ i

/-- The Frobenius `F_i` on `H^i_c(C°_{x,k̄}, ℱ_ρ)` is a linear automorphism. -/
def frobEquiv (i : ℤ) : cohH x ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] cohH x ℓ ρ hρ i :=
  (asIso (frobH x ℓ ρ hρ i)).toLinearEquiv

/-- **Trace data for the curve Kummer sheaf of `cs`**: the cohomology of `ℱ_ρ` on `C°_x` computes
`curveSum cs x φ n` as the alternating trace of `F^n`, `n ≥ 1`. -/
theorem exists_traceData (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (φ : ∀ n : ℕ, 1 ≤ n → GaloisField p N →+* GaloisField p (N * n)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : ℓ ≠ p) (ι : ℚ_[ℓ] →+* ℂ)
      (ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ])
      (hρ : Continuous ρ),
      ∀ n : ℕ, 1 ≤ n →
        ι (∑ i ∈ Finset.Icc (0 : ℤ) 2, (-1 : ℚ_[ℓ]) ^ i *
          LinearMap.trace ℚ_[ℓ] (cohH x ℓ ρ hρ i)
            (((frobEquiv ℓ ρ hρ i : cohH x ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] cohH x ℓ ρ hρ i) :
              cohH x ℓ ρ hρ i →ₗ[ℚ_[ℓ]] cohH x ℓ ρ hρ i) ^ n)) =
          CurveEuler.curveSum cs x φ n := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨ℓ, hℓprime, hlt, hmod⟩ := exists_aux_prime p hp2
  haveI : Fact ℓ.Prime := ⟨hℓprime⟩
  have hdiv : p - 1 ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓprime.one_le).1 hmod.symm
  have hℓ : ℓ ≠ p := hlt.ne'
  obtain ι := (nonempty_padic_ringHom_complex (ℓ := ℓ)).some
  obtain ⟨ρ, hρ, hFrob⟩ := exists_kummerRep x ℓ ι hdiv cs
  refine ⟨ℓ, inferInstance, hℓ, ι, ρ, hρ, fun n hn => ?_⟩
  have h1 := traceFormula_closed ℓ hℓ ρ hρ n hn
  simp_rw [trace_pow_fin_one] at h1
  have h2 := pointSum_eq_curveSum ℓ ι cs
    (fun y => ((ρ (geometricFrobeniusFamily (curveHom x) (curveBase x) y) :
      GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) hFrob n hn φ
  rw [h1] at h2
  rw [← h2]
  congr 1
  have hs : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [add_assoc]
  rfl

end DirichletWeylBound.CharSum.Curve
