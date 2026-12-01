
import Mathlib
import LeanEval.Chowla.ChowlaDraft.MobiusDegreeSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Monic polynomials of degree `d - 1` and the evaluation hyperplane

For a finite set `s` of `d` points of a field `F`, evaluation at `s` is a bijection from monic
polynomials of degree `d - 1` onto the affine hyperplane `∑ c_a y_a = 1` of `F^s`, where
`c_a = coeff_{d-1} (Lagrange basis polynomial at a)` is nonzero.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- The top Lagrange coefficients (`1 / ∏_{b ≠ a} (a - b)`). -/
noncomputable def lagrangeTopCoeff (s : Finset F) (a : F) : F :=
  (Lagrange.basis s id a).coeff (#s - 1)

/-- The top Lagrange coefficients are nonzero. -/
theorem lagrangeTopCoeff_ne_zero (s : Finset F) {a : F} (ha : a ∈ s) : lagrangeTopCoeff s a ≠ 0 := by
  have hinj : Set.InjOn (id : F → F) s := Function.injective_id.injOn
  have h0 := Lagrange.basis_ne_zero hinj ha
  have := Lagrange.natDegree_basis hinj ha
  have h := leadingCoeff_ne_zero.2 h0
  rw [leadingCoeff, this] at h
  exact h

/-- For `deg p < #s`, the coefficient of `X^{#s-1}` in `p` is `∑ₐ cₐ p(a)` with the top Lagrange coefficients `cₐ`. -/
theorem coeff_eq_sum_lagrangeTopCoeff (s : Finset F) {p : F[X]} (hp : p.degree < #s) :
    p.coeff (#s - 1) = ∑ a ∈ s, lagrangeTopCoeff s a * p.eval a := by
  have hinj : Set.InjOn (id : F → F) s := Function.injective_id.injOn
  conv_lhs => rw [Lagrange.eq_interpolate hinj hp]
  rw [Lagrange.interpolate_apply, finset_sum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul, lagrangeTopCoeff]
  simp [mul_comm]

/-- Evaluation at `s` identifies monic polynomials of degree `#s - 1` with the hyperplane
`∑ c_a y_a = 1`. -/
theorem tsum_monicDegree_eq_sum_hyperplane [Fintype F] (s : Finset F) (hs : 0 < #s)
    (Ψ : (s → F) → ℂ) :
    ∑' f : {f : F[X] // f.Monic ∧ f.natDegree = #s - 1}, Ψ (fun a => f.val.eval (a : F)) =
      ∑ y ∈ (Finset.univ : Finset (s → F)).filter
        (fun y => ∑ a : s, lagrangeTopCoeff s a * y a = 1), Ψ y := by
  classical
  haveI : Finite {f : F[X] // f.Monic ∧ f.natDegree = #s - 1} := by
    exact inferInstanceAs (Finite (MonicDegree F (#s - 1)))
  letI := Fintype.ofFinite {f : F[X] // f.Monic ∧ f.natDegree = #s - 1}
  have hdeg : ∀ f : {f : F[X] // f.Monic ∧ f.natDegree = #s - 1}, f.val.degree < #s := by
    intro f
    rw [degree_eq_natDegree f.2.1.ne_zero, f.2.2]
    exact_mod_cast Nat.sub_lt hs one_pos
  rw [tsum_fintype]
  refine Finset.sum_bij (fun f _ => fun a : s => f.val.eval (a : F)) ?_ ?_ ?_ ?_
  · intro f _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.sum_coe_sort s (fun a => lagrangeTopCoeff s a * f.val.eval a),
      ← coeff_eq_sum_lagrangeTopCoeff s (hdeg f)]
    have := f.2.1.coeff_natDegree
    rwa [f.2.2] at this
  · intro f _ g _ h
    apply Subtype.ext
    exact eq_of_degrees_lt_of_eval_finset_eq s (hdeg f) (hdeg g)
      (fun x hx => congrFun h ⟨x, hx⟩)
  · intro y hy
    rw [Finset.mem_filter] at hy
    set r : F → F := fun a => if h : a ∈ s then y ⟨a, h⟩ else 0 with hr
    have hinj : Set.InjOn (id : F → F) s := Function.injective_id.injOn
    set p := Lagrange.interpolate s id r with hp
    have hpdeg : p.degree < #s := Lagrange.degree_interpolate_lt r hinj
    have hev : ∀ (a : F) (ha : a ∈ s), p.eval a = y ⟨a, ha⟩ := by
      intro a ha
      have h2 : p.eval a = r a := Lagrange.eval_interpolate_at_node r hinj ha
      rw [h2]
      simp [hr, ha]
    have hcoeff : p.coeff (#s - 1) = 1 := by
      rw [coeff_eq_sum_lagrangeTopCoeff s hpdeg, ← hy.2,
        ← Finset.sum_coe_sort s (fun a => lagrangeTopCoeff s a * p.eval a)]
      exact Finset.sum_congr rfl fun a _ => by rw [hev a a.2]
    have hp0 : p ≠ 0 := by
      intro h; rw [h, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
    have hnd : p.natDegree = #s - 1 := by
      apply le_antisymm
      · have := (natDegree_lt_iff_degree_lt hp0).2 hpdeg
        omega
      · exact le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
    refine ⟨⟨p, ?_, hnd⟩, Finset.mem_univ _, ?_⟩
    · rw [Monic, leadingCoeff, hnd, hcoeff]
    · funext a
      exact hev a a.2
  · intro f _
    rfl

end ChowlaAndTwinPrimeOverFqT
