module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.RiemannRoch.Genus.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Genus bounds from pole divisors of a basis

In the chart model of a function field, the genus is bounded by the sum of the pole divisors of any explicit basis of `K` over `k(X)`, and in particular by a uniform effective pole bound for a power basis.
-/

@[expose] public section

namespace FunctionField.Chart
open scoped Polynomial RatFunc WithZero
noncomputable section
variable (k K : Type*) [Field k] [Field K]
variable [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K] [IsScalarTower k k[X] K]
  [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]

/-- The genus is bounded by the sum of pole divisors of any explicit chart basis. -/
theorem genus_le_basis_pole_bound {n : ℕ} (b : Module.Basis (Fin n) k⟮X⟯ K) :
    (genus k K : ℤ) ≤ deg k K (basisPoleBound k K b) + 1 - n := by
  classical
  have hnrank : Module.finrank k⟮X⟯ K = n := by
    simpa using Module.finrank_eq_card_basis b
  have hn : 0 < n := hnrank ▸ Module.finrank_pos (R := k⟮X⟯) (M := K)
  let C := basisPoleBound k K b
  let B := polarDivisor k K (XK k K)
  apply genus_le_of_family k K B C
  · intro r
    have hdeg : deg k K (C + r • B) = deg k K C + (r : ℤ) * deg k K B := by
      rw [deg_add, deg_nsmul]
    have hell := ell_family_ge (k := k) (K := K) (n := n) (r := r) b
    have hBdeg : deg k K B = (n : ℤ) := by
      rw [show B = polarDivisor k K (XK k K) from rfl, deg_polarX_eq_finrank, hnrank]
    have hcast : (n * (r + 1) : ℤ) ≤ ell k K (C + r • B) := Nat.cast_le.mpr hell
    dsimp only [defect]
    rw [hdeg, hBdeg]
    linarith
  · intro m
    refine ⟨m.toNat, ?_⟩
    have hell := ell_family_ge (k := k) (K := K) (n := n) (r := m.toNat) b
    have hcast : (n * (m.toNat + 1) : ℤ) ≤ ell k K (C + m.toNat • B) := Nat.cast_le.mpr hell
    have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    have hm : m ≤ (m.toNat : ℤ) := by omega
    nlinarith [Int.natCast_nonneg m.toNat]

omit [Algebra k K] [IsScalarTower k k[X] K] [IsFullConstantField k K] in
/-- An effective divisor containing a function also dominates its actual pole divisor. -/
theorem polarDivisor_le_of_memRRspace {D : DivisorA k K} (hD : 0 ≤ D) {x : K}
    (hx : memRRspace k K D x) : polarDivisor k K x ≤ D := by
  classical
  by_cases hx0 : x = 0
  · simpa [hx0, polarDivisor_zero] using hD
  · intro v
    have hv := hx v
    have hval := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (Units.mk0 x hx0)) v
    change placeValuation k K v x =
      WithZero.exp (-(principalDivisorA k K (Additive.ofMul (Units.mk0 x hx0)) v)) at hval
    change placeValuation k K v x ≤ WithZero.exp (D v) at hv
    rw [hval] at hv
    simp only [polarDivisor, dite_eq_right hx0, Finsupp.sup_apply, Finsupp.neg_apply,
      Finsupp.zero_apply]
    exact max_le (WithZero.exp_le_exp.mp hv) (hD v)

/-- Effective bounds for the explicit basis elements give a numerical genus bound. -/
theorem genus_le_basis_effective_divisors {n : ℕ}
    (b : Module.Basis (Fin n) k⟮X⟯ K) (D : Fin n → DivisorA k K)
    (hD : ∀ i, 0 ≤ D i) (hb : ∀ i, memRRspace k K (D i) (b i)) :
    (genus k K : ℤ) ≤ deg k K (∑ i, D i) + 1 - n := by
  have hle : basisPoleBound k K b ≤ ∑ i, D i := by
    unfold basisPoleBound
    exact Finset.sum_le_sum fun i _ => polarDivisor_le_of_memRRspace k K (hD i) (hb i)
  have hd := deg_mono k K hle
  have hg := genus_le_basis_pole_bound k K b
  omega

/-- A power basis and one effective pole bound suffice for a uniform genus bound. -/
theorem genus_le_power_basis_pole_bound (b : PowerBasis k⟮X⟯ K)
    (D : DivisorA k K) (hD : 0 ≤ D) (hb : memRRspace k K D b.gen) :
    (genus k K : ℤ) ≤ (b.dim : ℤ)^2 * deg k K D + 1 - b.dim := by
  classical
  have hmem : ∀ i : Fin b.dim, memRRspace k K (b.dim • D) (b.basis i) := by
    intro i
    rw [b.basis_eq_pow]
    exact memRRspace.memRRspace_mono (k := k) (K := K)
      (nsmul_le_nsmul_polar (k := k) (K := K) hD (Nat.le_of_lt i.isLt))
      (memRRspace.pow_mem (k := k) (K := K) hb (i : ℕ))
  have heff : 0 ≤ b.dim • D := nsmul_nonneg hD _
  have hg := genus_le_basis_effective_divisors k K b.basis
    (fun _ => b.dim • D) (fun _ => heff) hmem
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    deg_nsmul, pow_two, mul_assoc] using hg

end
end FunctionField.Chart
