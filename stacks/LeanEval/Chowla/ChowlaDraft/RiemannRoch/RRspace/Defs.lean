module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Basic
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.LocalResidue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-
Copyright (c) 2026 Guanghao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guanghao Li
-/

/-!
# Riemann–Roch spaces `L(D)`

This file defines the Riemann–Roch space `RRspace` of a divisor on a function field, its
dimension `ell`, closure properties of membership, and invariance of `ell` under adding a
principal divisor (`ell_add_principal`).
-/

@[expose] public section

open scoped nonZeroDivisors Polynomial RatFunc WithZero

noncomputable section

namespace FunctionField.Chart

lemma exp_neg_mul_lt_one_iff_le (x : ℤᵐ⁰) (n : ℤ) :
    WithZero.exp (-n) * x < 1 ↔ x ≤ WithZero.exp (n - 1) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← WithZero.log_lt_log (mul_ne_zero WithZero.exp_ne_zero hx) one_ne_zero]
  rw [WithZero.log_mul WithZero.exp_ne_zero hx, WithZero.log_exp, WithZero.log_one]
  rw [← WithZero.log_le_iff_le_exp hx]
  omega

variable (k K : Type*) [Field k] [Field K]

variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]

/-- The classical decidable equality on `k(X)` used by the coordinate places. -/
local instance instDecidableEqRatFuncRRspace : DecidableEq k⟮X⟯ := Classical.decEq _

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem nonempty_placeA : Nonempty (PlaceA k K) := by
  let P : Ideal k[X] := Ideal.span {Polynomial.X}
  let : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X
  obtain ⟨Q, hQprime, hQunder⟩ :=
    P.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := ringOfIntegers k K) (by simp)
  have hQ0 : Q ≠ ⊥ := by
    intro hQ
    have hP : P = ⊥ := by simpa [hQ] using hQunder.symm
    have hX : Polynomial.X ∈ P := Ideal.subset_span (Set.mem_singleton _)
    rw [hP, Ideal.mem_bot] at hX
    exact Polynomial.X_ne_zero hX
  exact ⟨Sum.inl ⟨Q, hQprime, hQ0⟩⟩

/-- A function belongs to the Riemann–Roch space of `D` when its valuation at every place `v`
is at most `WithZero.exp (D v)`, i.e. `ord_v f ≥ -D v` in additive notation. The zero function
belongs trivially since its valuation is `0`. -/
def memRRspace (D : DivisorA k K) (f : K) : Prop :=
  ∀ v, placeValuation k K v f ≤ WithZero.exp (D v)

namespace memRRspace

variable {D : DivisorA k K}

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem zero_mem (D : DivisorA k K) : memRRspace k K D 0 := fun v => by
  rw [map_zero]
  exact zero_le

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem add_mem {f g : K} (hf : memRRspace k K D f) (hg : memRRspace k K D g) :
    memRRspace k K D (f + g) := fun v =>
  le_trans (Valuation.map_add _ f g) (max_le (hf v) (hg v))

theorem smul_mem (c : k) {f : K} (hf : memRRspace k K D f) :
    memRRspace k K D (c • f) := fun v => by
  rw [Algebra.smul_def, map_mul]
  calc placeValuation k K v (algebraMap k K c) * placeValuation k K v f
      ≤ 1 * WithZero.exp (D v) :=
        mul_le_mul' (placeValuation_algebraMap_le_one k K v c) (hf v)
    _ = WithZero.exp (D v) := one_mul _

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem one_mem : memRRspace k K 0 1 := fun v => by
  rw [Valuation.map_one (placeValuation k K v)]
  show (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp ((0 : DivisorA k K) v)
  rw [Finsupp.zero_apply, ← WithZero.exp_zero]

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem mul_mem {D E : DivisorA k K} {f g : K} (hf : memRRspace k K D f)
    (hg : memRRspace k K E g) :
    memRRspace k K (D + E) (f * g) := fun v => by
  rw [Valuation.map_mul (placeValuation k K v), Finsupp.add_apply]
  calc placeValuation k K v f * placeValuation k K v g
        ≤ WithZero.exp (D v) * WithZero.exp (E v) := mul_le_mul' (hf v) (hg v)
    _ = WithZero.exp (D v + E v) := by rw [← WithZero.exp_add]

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem memRRspace_mono {D E : DivisorA k K} (h : D ≤ E) {f : K} (hf : memRRspace k K D f) :
    memRRspace k K E f := fun v =>
  (hf v).trans (WithZero.exp_le_exp.mpr (h v))

omit [Algebra k K] [IsScalarTower k k[X] K] in
theorem pow_mem {D : DivisorA k K} {f : K} (hf : memRRspace k K D f) :
    ∀ n : ℕ, memRRspace k K (n • D) (f ^ n) := by
  intro n
  induction n with
  | zero =>
      simpa using one_mem (k := k) (K := K)
  | succ n ih =>
      rw [succ_nsmul, pow_succ]
      exact mul_mem (k := k) (K := K) ih hf

end memRRspace

/-- The Riemann–Roch space `L(D)`. -/
def RRspace (D : DivisorA k K) : Submodule k K where
  carrier := {f | memRRspace k K D f}
  zero_mem' := memRRspace.zero_mem (k := k) (K := K) D
  add_mem' hf hg := memRRspace.add_mem (k := k) (K := K) hf hg
  smul_mem' c _ hf := memRRspace.smul_mem (k := k) (K := K) c hf

/-- The dimension `ℓ(D)`. -/
noncomputable def ell (D : DivisorA k K) : ℕ :=
  Module.finrank k (RRspace k K D)

@[simp]
theorem mem_RRspace_iff (D : DivisorA k K) (f : K) :
    f ∈ RRspace k K D ↔ memRRspace k K D f := by
  simp [RRspace]

theorem RRspace_mono {D D' : DivisorA k K} (h : D ≤ D') :
    RRspace k K D ≤ RRspace k K D' := by
  intro f hf
  rw [mem_RRspace_iff] at hf ⊢
  exact fun v => (hf v).trans (WithZero.exp_le_exp.mpr (h v))

/-- Multiplication by a nonzero function identifies `L(D + (x))` with `L(D)`. -/
noncomputable def RRspaceAddPrincipalEquiv (D : DivisorA k K) (x : Kˣ) :
    RRspace k K (D + principalDivisorA k K (Additive.ofMul x)) ≃ₗ[k]
      RRspace k K D where
  toFun f := ⟨(x : K) * f.val, by
    intro v
    change placeValuation k K v ((x : K) * f.val) ≤ WithZero.exp (D v)
    rw [map_mul]
    have hxval := placeValuation_eq_exp_neg_principalDivisor k K (Additive.ofMul x) v
    change placeValuation k K v (x : K) =
      WithZero.exp (-(principalDivisorA k K (Additive.ofMul x) v)) at hxval
    rw [hxval]
    have hf := f.property v
    rw [Finsupp.add_apply, WithZero.exp_add] at hf
    calc
      WithZero.exp (-(principalDivisorA k K (Additive.ofMul x) v)) *
          placeValuation k K v f.val ≤
          WithZero.exp (-(principalDivisorA k K (Additive.ofMul x) v)) *
            (WithZero.exp (D v) *
              WithZero.exp (principalDivisorA k K (Additive.ofMul x) v)) :=
        mul_le_mul_right hf _
      _ = WithZero.exp (D v) := by
        rw [← WithZero.exp_add, ← WithZero.exp_add]
        congr 1
        ring⟩
  invFun f := ⟨((x⁻¹ : Kˣ) : K) * f.val, by
    intro v
    change placeValuation k K v (((x⁻¹ : Kˣ) : K) * f.val) ≤
      WithZero.exp ((D + principalDivisorA k K (Additive.ofMul x)) v)
    rw [map_mul]
    have hxinv := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (x⁻¹ : Kˣ)) v
    have hxinv' : placeValuation k K v ((x⁻¹ : Kˣ) : K) =
        WithZero.exp (principalDivisorA k K (Additive.ofMul x) v) := by
      change placeValuation k K v ((x⁻¹ : Kˣ) : K) = _ at hxinv ⊢
      simpa using hxinv
    rw [hxinv', Finsupp.add_apply, WithZero.exp_add]
    calc
      WithZero.exp (principalDivisorA k K (Additive.ofMul x) v) *
          placeValuation k K v f.val ≤
          WithZero.exp (principalDivisorA k K (Additive.ofMul x) v) *
            WithZero.exp (D v) := mul_le_mul_right (f.property v) _
      _ = WithZero.exp (D v) *
          WithZero.exp (principalDivisorA k K (Additive.ofMul x) v) := mul_comm _ _⟩
  left_inv f := Subtype.ext (by
    change ((x⁻¹ : Kˣ) : K) * ((x : K) * f.val) = f.val
    rw [← mul_assoc, Units.inv_mul, one_mul])
  right_inv f := Subtype.ext (by
    change (x : K) * (((x⁻¹ : Kˣ) : K) * f.val) = f.val
    rw [← mul_assoc, Units.mul_inv, one_mul])
  map_add' f g := by
    apply Subtype.ext
    exact mul_add (x : K) f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    change (x : K) * (c • f.val) = c • ((x : K) * f.val)
    simp only [Algebra.smul_def]
    ring

/-- Riemann–Roch dimensions are invariant under adding a principal divisor. -/
theorem ell_add_principal (D : DivisorA k K) (x : Kˣ) :
    ell k K (D + principalDivisorA k K (Additive.ofMul x)) = ell k K D := by
  exact (RRspaceAddPrincipalEquiv k K D x).finrank_eq

end FunctionField.Chart
