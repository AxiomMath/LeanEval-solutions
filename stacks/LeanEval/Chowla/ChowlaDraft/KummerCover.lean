module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierIrreducible
public import LeanEval.Chowla.ChowlaDraft.KummerPolynomialValuations

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Tame scalar-twisted Kummer covers

Defines `KummerCoverData` (twist, points, exponents) and the function field `KummerCover D` obtained by adjoining an `m`-th root of the rational function `rhs`; proves the polynomial is irreducible and separable and the cover has degree `m`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial WithZero IsDedekindDomain
open scoped WithZero

/-- Explicit data for a tame, scalar-twisted Kummer cover. -/
structure KummerCoverData (k ι : Type*) [Field k] [Fintype ι] where
  m : ℕ
  m_pos : 0 < m
  tame : (m : k) ≠ 0
  point : ι → k
  point_injective : Function.Injective point
  exponent : ι → ℕ
  primitive : ∀ d : ℕ, 0 < d → (∀ i, m ∣ d*exponent i) → m ∣ d
  twist : k
  twist_ne_zero : twist ≠ 0

namespace KummerCoverData
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)

/-- The polynomial right-hand side `twist * ∏ (X - point i)^(exponent i)` of the Kummer equation. -/
noncomputable def rhsPolynomial : k[X] := C D.twist * ∏ i, (X-C (D.point i))^(D.exponent i)
/-- The right-hand side as a rational function. -/
noncomputable def rhs : RatFunc k := algebraMap k[X] (RatFunc k) D.rhsPolynomial
/-- The Kummer polynomial `Y^m - rhs` over `k(X)`. -/
noncomputable def polynomial : (RatFunc k)[X] := X^D.m-C D.rhs

/-- The right-hand side is nonzero. -/
theorem rhs_ne_zero : D.rhs ≠ 0 := by
  apply RatFunc.algebraMap_ne_zero
  exact mul_ne_zero (C_ne_zero.mpr D.twist_ne_zero)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _)))

/-- Valuation of the right-hand side at the branch point `point i`. -/
theorem rhs_valuation (i : ι) :
    (linearPolynomialPlace (D.point i)).valuation (RatFunc k) D.rhs =
      exp (-(D.exponent i : ℤ)) := by
  have ht : (linearPolynomialPlace (D.point i)).intValuation (C D.twist) = 1 := by
    apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
    change C D.twist ∉ Ideal.span {X-C (D.point i)}
    simpa only [Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_C] using D.twist_ne_zero
  unfold rhs rhsPolynomial
  rw [map_mul, map_mul, HeightOneSpectrum.valuation_of_algebraMap, ht, one_mul]
  exact linearPolynomialPlace_prod D.point D.point_injective D.exponent i

/-- The Kummer polynomial is irreducible over `k(X)`. -/
theorem irreducible : Irreducible D.polynomial := by
  apply kummer_irreducible_of_primitive_valuation_family
    (fun i => (linearPolynomialPlace (D.point i)).valuation (RatFunc k))
    (fun i => -(D.exponent i : ℤ)) D.m D.m_pos D.rhs D.rhs_ne_zero D.rhs_valuation
  intro d hd h
  apply D.primitive d hd
  intro i
  apply Int.natCast_dvd_natCast.mp
  simpa only [Nat.cast_mul, mul_neg, dvd_neg] using h i

/-- The Kummer polynomial is separable. -/
theorem separable : D.polynomial.Separable := by
  apply separable_X_pow_sub_C _ _ D.rhs_ne_zero
  intro h
  apply D.tame
  apply (algebraMap k (RatFunc k)).injective
  simpa only [map_natCast, map_zero] using h

/-- The Kummer polynomial has degree `m`. -/
@[simp] theorem polynomial_natDegree : D.polynomial.natDegree = D.m := natDegree_X_pow_sub_C

end KummerCoverData

/-- The actual field obtained from the indicated tame Kummer equation. -/
abbrev KummerCover {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι) :=
  AdjoinRoot D.polynomial

namespace KummerCoverData
variable {k ι : Type*} [Field k] [Fintype ι] (D : KummerCoverData k ι)
/-- Irreducibility of the Kummer polynomial packaged as a `Fact` instance. -/
instance irreducibleFact : Fact (Irreducible D.polynomial) := ⟨D.irreducible⟩

/-- The power basis `1, y, ..., y^(m-1)` of the Kummer cover over `k(X)`. -/
noncomputable def powerBasis : PowerBasis (RatFunc k) (KummerCover D) :=
  AdjoinRoot.powerBasis D.irreducible.ne_zero

/-- The power basis has dimension `m`. -/
@[simp] theorem powerBasis_dim : D.powerBasis.dim = D.m := by
  rw [powerBasis, AdjoinRoot.powerBasis_dim, polynomial_natDegree]

/-- The Kummer cover is finite-dimensional over `k(X)`. -/
instance finiteDimensional : FiniteDimensional (RatFunc k) (KummerCover D) :=
  Module.Finite.of_basis D.powerBasis.basis

/-- The Kummer cover is separable over `k(X)`. -/
instance isSeparable : Algebra.IsSeparable (RatFunc k) (KummerCover D) :=
  adjoinRoot_isSeparable_of_separable _ D.separable

/-- The Kummer cover has degree `m` over `k(X)`. -/
@[simp] theorem finrank : Module.finrank (RatFunc k) (KummerCover D) = D.m := by
  rw [D.powerBasis.finrank, D.powerBasis_dim]

/-- The distinguished root `y` with `y^m = rhs` in the Kummer cover. -/
noncomputable def root : KummerCover D := AdjoinRoot.root D.polynomial

/-- The generator of the power basis is the distinguished root. -/
@[simp] theorem powerBasis_gen : D.powerBasis.gen = D.root := rfl

/-- The root satisfies the Kummer equation `y^m = rhs`. -/
theorem root_equation : D.root^D.m = algebraMap (RatFunc k) (KummerCover D) D.rhs := by
  exact root_X_pow_sub_C_pow D.m D.rhs

/-- The Kummer root is nonzero. -/
theorem root_ne_zero : D.root ≠ 0 := by
  intro h
  have heq := D.root_equation
  rw [h, zero_pow D.m_pos.ne'] at heq
  have hn : algebraMap (RatFunc k) (KummerCover D) D.rhs ≠ 0 := by simpa using D.rhs_ne_zero
  exact hn heq.symm

/-- The Kummer cover is a function field with full constant field over `k`. -/
theorem chart : FunctionField k (KummerCover D) ∧
    IsScalarTower k k[X] (KummerCover D) ∧
    IsScalarTower k[X] (RatFunc k) (KummerCover D) ∧
    IsScalarTower k (RatFunc k) (KummerCover D) := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end KummerCoverData
end ChowlaAndTwinPrimeOverFqT
