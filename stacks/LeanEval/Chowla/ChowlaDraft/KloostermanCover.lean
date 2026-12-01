module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierIrreducible
public import LeanEval.Chowla.ChowlaDraft.ArtinSchreierPole

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Kloosterman Artin–Schreier cover

The function field `KloostermanCover p a b c` obtained by adjoining a root `y` of `y^p - y = aX + b/X + c` to `k(X)`; it is irreducible, finite separable of degree `p`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial

/-- The actual Kloosterman Artin–Schreier polynomial is irreducible, even when `b = 0`. -/
theorem kloosterman_artinSchreier_irreducible {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {a : k} (ha : a ≠ 0) (b c : k) :
    Irreducible (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c)) := by
  exact artinSchreierPolynomial_irreducible_of_no_root p _
    (kloostermanTwistRatFunc_ne_pow_sub Fact.out ha b c)

/-- The function field obtained by adjoining `y` with `y^p-y = aX+b/X+c`. -/
abbrev KloostermanCover {k : Type*} [Field k] (p : ℕ) (a b c : k) :=
  AdjoinRoot (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c))

/-- The Kloosterman cover is a field, as an instance of irreducibility. -/
instance kloostermanCover_irreducible {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] :
    Fact (Irreducible (artinSchreierPolynomial p (kloostermanTwistRatFunc a b c))) :=
  ⟨kloosterman_artinSchreier_irreducible p (NeZero.ne a) b c⟩

/-- The Kloosterman cover is finite-dimensional over `k(X)`. -/
instance kloostermanCover_finiteDimensional {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] :
    FiniteDimensional (RatFunc k) (KloostermanCover p a b c) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis
    (artinSchreierPolynomial_ne_zero (Fact.out : p.Prime).one_lt _)).basis

/-- The Kloosterman cover is separable over `k(X)`. -/
instance kloostermanCover_isSeparable {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] :
    Algebra.IsSeparable (RatFunc k) (KloostermanCover p a b c) :=
  adjoinRoot_isSeparable_of_separable _ (artinSchreierPolynomial_separable p _)

/-- The degree of the actual cover is exactly `p`. -/
theorem kloostermanCover_finrank {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] :
    Module.finrank (RatFunc k) (KloostermanCover p a b c) = p := by
  rw [(AdjoinRoot.powerBasis
    (artinSchreierPolynomial_ne_zero (Fact.out : p.Prime).one_lt _)).finrank,
    AdjoinRoot.powerBasis_dim, artinSchreierPolynomial_natDegree (Fact.out : p.Prime).one_lt]

/-- The distinguished coordinate of the actual cover. -/
noncomputable def kloostermanCoverRoot {k : Type*} [Field k] (p : ℕ) (a b c : k) :
    KloostermanCover p a b c := AdjoinRoot.root _

/-- The distinguished coordinate satisfies the defining Artin–Schreier equation. -/
theorem kloostermanCoverRoot_equation {k : Type*} [Field k] (p : ℕ) (a b c : k) :
    (kloostermanCoverRoot p a b c)^p-kloostermanCoverRoot p a b c =
      algebraMap (RatFunc k) (KloostermanCover p a b c) (kloostermanTwistRatFunc a b c) := by
  have h : aeval (kloostermanCoverRoot p a b c)
      (X^p-X-C (kloostermanTwistRatFunc a b c)) = 0 := by
    exact (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h

/-- The adjoined coordinate does not come from the rational-function base field. -/
theorem kloostermanCoverRoot_not_in_base {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] (r : RatFunc k) :
    algebraMap (RatFunc k) (KloostermanCover p a b c) r ≠ kloostermanCoverRoot p a b c := by
  intro h
  have heq := kloostermanCoverRoot_equation p a b c
  rw [←h, ←map_pow, ←map_sub] at heq
  have heq' := (algebraMap (RatFunc k) (KloostermanCover p a b c)).injective heq
  exact kloostermanTwistRatFunc_ne_pow_sub Fact.out (NeZero.ne a) b c r heq'.symm

/-- All scalar maps in the coordinate chart are compatible. -/
theorem kloostermanCover_chart {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (a b c : k) [NeZero a] :
    FunctionField k (KloostermanCover p a b c) ∧
    IsScalarTower k k[X] (KloostermanCover p a b c) ∧
    IsScalarTower k[X] (RatFunc k) (KloostermanCover p a b c) ∧
    IsScalarTower k (RatFunc k) (KloostermanCover p a b c) := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end ChowlaAndTwinPrimeOverFqT
