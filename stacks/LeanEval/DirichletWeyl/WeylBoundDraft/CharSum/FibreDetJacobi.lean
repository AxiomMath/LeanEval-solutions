module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreForm
public import Mathlib.NumberTheory.JacobiSum.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# The plane sum `Σ_{s,t} χ(t) χ̄(1+s+t) χ̄(1+rs+r²t)` is a Jacobi sum of absolute value `q` (leaf
J2)

See `FibreDet.lean` for the context.  Proof: substitute `A = t`, `B = 1+s+t`; then
`1 + rs + r²t = (1-r) + rB + r(r-1)A`; scale `A = -(1-r)/(r(r-1)) A'`, `B = -(1-r)/r B'` to get
`unit × Σ_{A',B'} χ(A') χ̄(B') χ̄(1-A'-B')`, and since `χ χ̄ = 1` the inner sum over `A' + B' = 1 -
c` is
`-χ(-1)` for `c ≠ 1` and `(q-1) χ(-1)` for `c = 1`, so the total is `χ(-1) q`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Complex

local notation "conj" => starRingEnd ℂ

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The plane sum `Σ_{s,t} χ(t) χ̄(1+s+t) χ̄(1+rs+r²t)` (the sum of `λ` over the monic quadratics
`X² + sX + t`). -/
noncomputable def quadSum (χ : MulChar K ℂ) (r : K) : ℂ :=
  ∑ s : K, ∑ t : K, χ t * conj (χ (1 + s + t)) * conj (χ (1 + r * s + r ^ 2 * t))

/-- The normalized Jacobi-type sum `Σ_{A,B} χ(A) χ̄(B) χ̄(1-A-B)`. -/
noncomputable def jacS (χ : MulChar K ℂ) : ℂ :=
  ∑ A : K, ∑ B : K, χ A * conj (χ B) * conj (χ (1 - A - B))

theorem norm_apply_eq_one {χ : MulChar K ℂ} {u : K} (hu : u ≠ 0) : ‖χ u‖ = 1 := by
  have h : χ u * conj (χ u) = 1 := by
    rw [apply_mul_conj, div_self hu, map_one]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h2 : ‖χ u‖ ^ 2 = 1 := by exact_mod_cast h
  have := norm_nonneg (χ u)
  nlinarith

theorem inner_ne {χ : MulChar K ℂ} (hχ : χ ≠ 1) {m : K} (hm : m ≠ 0) :
    ∑ A : K, χ A * conj (χ (m - A)) = -χ (-1) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ m hm)]
  have : ∀ a : K, χ (m * a) * conj (χ (m - m * a)) =
      (χ m * conj (χ m)) * (χ a * χ⁻¹ (1 - a)) := by
    intro a
    have e : m - m * a = m * (1 - a) := by ring
    rw [e, map_mul, map_mul, MulChar.inv_apply', ← conj_apply_inv]
    simp only [map_mul]
    ring
  refine (Finset.sum_congr rfl fun a _ => this a).trans ?_
  rw [apply_mul_conj, div_self hm, map_one]
  simp only [one_mul]
  exact jacobiSum_nontrivial_inv hχ

theorem inner_zero (χ : MulChar K ℂ) :
    ∑ A : K, χ A * conj (χ (0 - A)) = χ (-1) * (Fintype.card K - 1) := by
  have : ∀ A : K, χ A * conj (χ (0 - A)) = if A = 0 then 0 else χ (-1) := by
    intro A
    split_ifs with h
    · simp [h, MulChar.map_zero]
    · rw [apply_mul_conj, zero_sub, div_neg, div_self h]
  simp only [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun A : K => ¬ A = 0).card = Fintype.card K - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [Finset.filter_eq']
  rw [this, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  ring

theorem jacS_eq {χ : MulChar K ℂ} (hχ : χ ≠ 1) : jacS χ = χ (-1) * Fintype.card K := by
  have h1 : jacS χ = ∑ C : K, conj (χ C) * ∑ A : K, χ A * conj (χ ((1 - C) - A)) := by
    unfold jacS
    have : ∀ A : K, ∑ B : K, χ A * conj (χ B) * conj (χ (1 - A - B)) =
        ∑ C : K, conj (χ C) * (χ A * conj (χ ((1 - C) - A))) := by
      intro A
      rw [← (Equiv.subLeft (1 - A)).sum_comp]
      refine Finset.sum_congr rfl fun C _ => ?_
      simp only [Equiv.subLeft_apply]
      have e : 1 - A - (1 - A - C) = C := by ring
      have e2 : 1 - C - A = 1 - A - C := by ring
      rw [e, e2]
      ring
    simp only [this]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h2 : ∀ C : K, ∑ A : K, χ A * conj (χ ((1 - C) - A)) =
      -χ (-1) + if C = 1 then χ (-1) * Fintype.card K else 0 := by
    intro C
    by_cases hC : C = 1
    · subst hC
      rw [sub_self, inner_zero]
      simp only [if_true]
      ring
    · rw [inner_ne hχ (sub_ne_zero.2 (Ne.symm hC))]
      simp [hC]
  rw [h1]
  simp only [h2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (1 : K)]
  simp only [Finset.mem_univ, if_true, map_one, one_mul]
  rw [← Finset.sum_mul, ← map_sum, MulChar.sum_eq_zero_of_ne_one hχ]
  simp

/-- Scaling: the sum with `c + bB + aA` is a unit multiple of `jacS`. -/
theorem scale_eq (χ : MulChar K ℂ) {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ A : K, ∑ B : K, χ A * conj (χ B) * conj (χ (c + b * B + a * A)) =
      χ (-c / a) * conj (χ (-c / b)) * conj (χ c) * jacS χ := by
  have hu : -c / a ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) ha
  have hv : -c / b ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) hb
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ _ hu)]
  unfold jacS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ _ hv), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [Equiv.coe_fn_mk, Equiv.mulLeft₀_apply]
  have e : c + b * (-c / b * B) + a * (-c / a * A) = c * (1 - A - B) := by
    field_simp; ring
  rw [e]
  simp only [map_mul]
  ring

/-- **(J2)** `‖quadSum χ r‖ = q` for `χ ≠ 1` and `r ≠ 0, 1` (a Jacobi sum `J(χ, χ̄, χ̄)`). -/
theorem norm_quadSum {χ : MulChar K ℂ} (hχ : χ ≠ 1) {r : K} (h0 : r ≠ 0) (h1 : r ≠ 1) :
    ‖quadSum χ r‖ = Fintype.card K := by
  have hc : 1 - r ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have ha : r ^ 2 - r ≠ 0 := by
    have : r ^ 2 - r = r * (r - 1) := by ring
    rw [this]; exact mul_ne_zero h0 (sub_ne_zero.2 h1)
  have e : quadSum χ r = ∑ A : K, ∑ B : K, χ A * conj (χ B) *
      conj (χ ((1 - r) + r * B + (r ^ 2 - r) * A)) := by
    unfold quadSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← (Equiv.subRight (1 + A)).sum_comp]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp only [Equiv.subRight_apply]
    have e1 : 1 + (B - (1 + A)) + A = B := by ring
    have e2 : 1 + r * (B - (1 + A)) + r ^ 2 * A = (1 - r) + r * B + (r ^ 2 - r) * A := by ring
    rw [e1, e2]
  rw [e, scale_eq χ ha h0 hc, jacS_eq hχ]
  have hu : -(1 - r) / (r ^ 2 - r) ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) ha
  have hv : -(1 - r) / r ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) h0
  simp only [norm_mul, Complex.norm_conj, norm_apply_eq_one hu, norm_apply_eq_one hv,
    norm_apply_eq_one hc, norm_apply_eq_one (neg_ne_zero.2 (one_ne_zero (α := K))), one_mul]
  simp

end DirichletWeylBound.CharSum
