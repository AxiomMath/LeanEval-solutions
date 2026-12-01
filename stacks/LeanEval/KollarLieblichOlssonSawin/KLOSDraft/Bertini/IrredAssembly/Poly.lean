module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Eval

set_option maxSynthPendingDepth 3

/-!
# Descending a nonzero polynomial from an extension field (helper for 10.1.15)

If `K/k` is a field extension and `p ∈ K[x_i]` is nonzero, there is a nonzero `F ∈ k[x_i]`
such that `F(s) ≠ 0 → p(s) ≠ 0` for every `k`-point `s`.  (Take a `k`-linear functional
`λ : K → k` not killing some coefficient of `p`, and `F = λ(p)` coefficientwise.)
-/

@[expose] public section

namespace KLOS.Bertini

open MvPolynomial

theorem exists_mvPolynomial_descent {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}
    (p : MvPolynomial ι K) (hp : p ≠ 0) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧
      ∀ s : ι → k, MvPolynomial.eval s F ≠ 0 → MvPolynomial.eval (fun i => algebraMap k K (s i)) p ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, p.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (MvPolynomial.ext _ _ (by simpa using h))
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual k K, l (p.coeff m) ≠ 0 := by
    by_contra h
    push Not at h
    exact hm ((Module.forall_dual_apply_eq_zero_iff k (p.coeff m)).mp h)
  refine ⟨∑ d ∈ p.support, MvPolynomial.monomial d (l (p.coeff d)), ?_, ?_⟩
  · intro h0
    have := congrArg (fun q => q.coeff m) h0
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single m] at this
    · simp only [if_true] at this
      exact hl this
    · intro b _ hb; simp [hb]
    · intro hmn
      exact absurd (MvPolynomial.mem_support_iff.mpr hm) hmn
  · intro s hs h0
    apply hs
    have h1 : l (MvPolynomial.eval (fun i => algebraMap k K (s i)) p) = 0 := by rw [h0]; simp
    rw [MvPolynomial.eval_eq] at h1
    rw [map_sum] at h1
    rw [MvPolynomial.eval_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [MvPolynomial.eval_monomial]
    have : (∏ i ∈ d.support, (algebraMap k K (s i)) ^ d i) = algebraMap k K (∏ i ∈ d.support, s i ^ d i) := by
      simp [map_prod]
    rw [this]
    have h2 : p.coeff d * algebraMap k K (∏ i ∈ d.support, s i ^ d i) =
        (∏ i ∈ d.support, s i ^ d i) • p.coeff d := by
      rw [Algebra.smul_def, mul_comm]
    rw [h2, map_smul, smul_eq_mul, mul_comm]
    simp [Finsupp.prod]

end KLOS.Bertini

end
