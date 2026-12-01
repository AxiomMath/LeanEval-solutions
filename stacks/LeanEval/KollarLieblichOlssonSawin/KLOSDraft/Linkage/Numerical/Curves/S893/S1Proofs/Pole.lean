module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs

set_option maxSynthPendingDepth 3

/-!
# S1: the algebraic core of `dominant_of_pole`

If `a ∉ 𝔪`, `b ∈ 𝔪` in a local ring `R`, and `τ a = F * τ b` for a ring map `τ : R → K` and
`F` is algebraic over `k` (a nonzero polynomial kills it), we get a contradiction.
-/

@[expose] public section

open Polynomial

namespace KLOS.S893

theorem pole_contra {k R K : Type*} [Field k] [CommRing R] [IsLocalRing R] [CommRing K]
    [Nontrivial K] (ρR : k →+* R) (ρK : k →+* K) (τ : R →+* K) (hτ : τ.comp ρR = ρK)
    (a b : R) (ha : a ∉ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R)
    (F : K) (hF : τ a = F * τ b) (q : k[X]) (hq : q ≠ 0) (hqF : eval₂ ρK F q = 0) : False := by
  set e := q.natDegree with he
  -- the homogenisation `Σ q_i a^i b^(e-i)`
  let h : R := ∑ i ∈ Finset.range (e + 1), ρR (q.coeff i) * a ^ i * b ^ (e - i)
  have hmax : IsLocalRing.maximalIdeal R ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  -- `τ h = b^e * q(F) = 0`
  have hτh : τ h = 0 := by
    have : τ h = (∑ i ∈ Finset.range (e + 1), ρK (q.coeff i) * F ^ i) * τ b ^ e := by
      simp only [h, map_sum, map_mul, map_pow, hF, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have : τ b ^ e = τ b ^ i * τ b ^ (e - i) := by rw [← pow_add]; congr 1; omega
      rw [← hτ] at *
      simp only [RingHom.comp_apply] at *
      rw [mul_pow, this]; ring
    rw [this, ← eval₂_eq_sum_range, hqF, zero_mul]
  -- `h ∈ 𝔪`, because `ker τ ⊆ 𝔪`
  have hker : h ∈ IsLocalRing.maximalIdeal R := by
    by_contra hh
    have hu : IsUnit h := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hh
    have := hu.map τ
    rw [hτh] at this
    exact not_isUnit_zero this
  -- the top term is `q_e a^e`, the others lie in `(b)`
  have hlow : ∑ i ∈ Finset.range e, ρR (q.coeff i) * a ^ i * b ^ (e - i) ∈
      IsLocalRing.maximalIdeal R := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have : e - i = (e - i - 1) + 1 := by have := Finset.mem_range.1 hi; omega
    rw [this, pow_succ, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ hb
  have htop : ρR (q.coeff e) * a ^ e ∈ IsLocalRing.maximalIdeal R := by
    have : h = ∑ i ∈ Finset.range e, ρR (q.coeff i) * a ^ i * b ^ (e - i) +
        ρR (q.coeff e) * a ^ e := by
      simp [h, Finset.sum_range_succ]
    rw [this] at hker
    exact (Ideal.add_mem_iff_right _ hlow).1 hker
  have hlead : q.coeff e ≠ 0 := by
    exact leadingCoeff_ne_zero.2 hq
  have hunit : IsUnit (ρR (q.coeff e)) := (isUnit_iff_ne_zero.2 hlead).map ρR
  have : a ^ e ∈ IsLocalRing.maximalIdeal R := by
    have := Ideal.mul_mem_left _ (↑(hunit.unit⁻¹) : R) htop
    simpa [← mul_assoc] using this
  exact ha ((IsLocalRing.maximalIdeal.isMaximal R).isPrime.mem_of_pow_mem e this)

end KLOS.S893
end
