module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RankinTraceFormula
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsRepresentation
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Definitions for the abstract "no geometric stable line" theorem (BLUEPRINT-CS.md, node V3)

* `frobSum f x Φ n = Σ_{y closed, deg y ∣ n} deg y · Φ(F_y^{n/deg y})`: the point sum over
  `U(𝔽_{p^n})`
  of a function `Φ` of `π₁(U, x)`.
* `frobSum_eq_sum`: finite-sum form (for `U` quasi-compact), `n > 0`.
* `PureHalf`, `SecondMomentBound`: the two hypotheses of `noStableLine_of_pure_secondMoment`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.NoStableLine

variable {p : ℕ} [Fact p.Prime] {U : Scheme.{0}} [ConnectedSpace U]
  (f : U ⟶ Spec (.of (ZMod p))) [LocallyOfFiniteType f] (x : GeometricPoint U)

/-- The point sum `Σ_{y closed, deg y ∣ n} deg y · Φ(F_y^{n/deg y})` over `U(𝔽_{p^n})`. -/
def frobSum {R : Type*} [NonAssocSemiring R] (Φ : EtaleFundamentalGroup U x → R) (n : ℕ) : R :=
  ∑ᶠ (y : closedPoints U) (_ : residueDegree f y.1 ∣ n),
    (residueDegree f y.1 : R) * Φ (geometricFrobeniusFamily f x y ^ (n / residueDegree f y.1))

/-- Finite-sum form of `frobSum` for `n > 0` and `f` quasi-compact. -/
theorem frobSum_eq_sum [QuasiCompact f] {R : Type*} [NonAssocSemiring R]
    (Φ : EtaleFundamentalGroup U x → R) {n : ℕ} (hn : 0 < n) :
    frobSum f x Φ n = ∑ y ∈ (finite_setOf_closedPoints_residueDegree_le f n).toFinset,
      if residueDegree f y.1 ∣ n then
        (residueDegree f y.1 : R) * Φ (geometricFrobeniusFamily f x y ^ (n / residueDegree f y.1))
      else 0 := by
  classical
  unfold frobSum
  simp only [finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro y hy
  simp only [Function.mem_support, ne_eq] at hy
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_contra hlt
  apply hy
  rw [ite_eq_right]
  intro hd
  exact hlt (Nat.le_of_dvd hn hd)

/-- Real parts commute with `frobSum`. -/
theorem frobSum_re [QuasiCompact f] (Φ : EtaleFundamentalGroup U x → ℂ) {n : ℕ} (hn : 0 < n) :
    frobSum f x (fun g => (Φ g).re) n = (frobSum f x Φ n).re := by
  classical
  rw [frobSum_eq_sum f x _ hn, frobSum_eq_sum f x _ hn, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · simp
  · simp

/-- Affine combinations commute with `frobSum`. -/
theorem frobSum_const_add_mul [QuasiCompact f] (c b : ℝ) (Φ : EtaleFundamentalGroup U x → ℝ)
    {n : ℕ} (hn : 0 < n) :
    frobSum f x (fun g => c + b * Φ g) n = c * frobSum f x (fun _ => (1 :
        ℝ)) n + b * frobSum f x Φ n := by
  classical
  rw [frobSum_eq_sum f x _ hn, frobSum_eq_sum f x _ hn, frobSum_eq_sum f x _ hn, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · ring
  · simp

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Purity of weight one**: every Frobenius eigenvalue at a closed point `y` has absolute value
`(#κ(y))^{1/2} = p^{deg y / 2}`. -/
def PureHalf (ι : ℚ_[ℓ] →+* ℂ) (σ : EtaleFundamentalGroup U x →* GL (Fin 2) ℚ_[ℓ]) : Prop :=
  ∀ (y : closedPoints U) (z : ℂ),
    ((((σ (geometricFrobeniusFamily f x y) : GL (Fin 2) ℚ_[ℓ]) :
      Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).charpoly).map ι).IsRoot z →
      ‖z‖ = Real.sqrt ((p : ℝ) ^ residueDegree f y.1)

/-- **Second moment bound**: `Σ_{U(𝔽_{p^n})} |Tr σ(F)|² = p^{2n} + O(p^{3n/2})`. -/
def SecondMomentBound (ι : ℚ_[ℓ] →+* ℂ) (σ : EtaleFundamentalGroup U x →* GL (Fin 2)
    ℚ_[ℓ]) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |frobSum f x (fun g => ‖ι (Matrix.trace ((σ g : GL (Fin 2) ℚ_[ℓ]) : Matrix (Fin 2) (Fin 2)
        ℚ_[ℓ]))‖ ^ 2) n
        - (p : ℝ) ^ (2 * n)| ≤ C * Real.sqrt p ^ (3 * n)

end DirichletWeylBound.CharSum.NoStableLine
