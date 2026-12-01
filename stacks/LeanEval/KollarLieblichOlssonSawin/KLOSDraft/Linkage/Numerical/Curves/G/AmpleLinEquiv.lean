module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.GLemmas

set_option maxSynthPendingDepth 3

/-!
# (G0) Ampleness of a `ℚ`-Cartier divisor is invariant under linear equivalence

If `D - n₀ H = div g` and `div f + n H ≥ 0`, then `f' = f^{n₀} g^{-n}` satisfies
`div f' + n D = n₀ (div f + n H)`, which has the same support (and the same nonnegativity).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.GProofs

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_pow' {f : X.functionField} (hf : f ≠ 0) (x : X) (m : ℕ) :
    X.ord (f ^ m) x = m * X.ord f x := by
  induction m with
  | zero => simp [pow_zero, ord_one]
  | succ m ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero m hf) hf, ih]
    push_cast; ring

theorem isAmpleDiv_of_linEquiv (H : Div X) (hH : IsAmpleDiv H) (n : ℕ) (hn : 1 ≤ n) (D : Div X)
    (hD : LinEquiv X D (n • H)) : IsAmpleDiv D := by
  obtain ⟨g, hg, hgD⟩ := hD
  intro x
  obtain ⟨m, hm, f, hf, hpos, U, hU, hxU, hUeq⟩ := hH x
  have key : divisorOf (f ^ n * (g⁻¹) ^ m) + m • D = n • (divisorOf f + m • H) := by
    funext y
    have h1 := hgD y
    have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
    simp only [divisorOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at h1 ⊢
    rw [Scheme.ord_mul (pow_ne_zero _ hf) (pow_ne_zero _ hgi), ord_pow' hf, ord_pow' hgi,
      ord_inv hg]
    linear_combination (-(m : ℤ)) * h1
  refine ⟨m, hm, f ^ n * (g⁻¹) ^ m, mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ (inv_ne_zero hg)),
    ?_, U, hU, hxU, ?_⟩
  · rw [key]
    intro y
    have := hpos y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    positivity
  · rw [key, hUeq]
    congr 1
    unfold Div.supp
    have : Function.support (n • (divisorOf f + m • H)) = Function.support (divisorOf f + m • H) := by
      ext y
      simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul]
      have hn0 : (n : ℤ) ≠ 0 := by omega
      simp [hn0]
      intro _; omega
    rw [this]

end KLOS.GProofs

end
