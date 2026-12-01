module
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckePrimeRecursion
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.HeckePrimeRecursion

/-- Real normalized prime data force all positive good coefficients to be real. -/
theorem conj_eq (q : ℕ) {a : ℕ → ℝ} {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      (a p:ℂ)*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=1) (n : ℕ) (hn : 0<n) (hnq : n.Coprime q) : star (f n)=f n := by
  apply eq_of_one q (a := fun p => (a p:ℂ)) (f := fun n => star (f n)) (g := f) ?_ hf ?_ n hn hnq
  · intro p hp hpq k hk hkq
    have hh := congrArg star (hf p hp hpq k hk hkq)
    simpa only [star_add,star_mul,apply_ite,star_zero,Complex.star_def,Complex.conj_ofReal,mul_comm] using hh
  · simp [h₁]

/-- The complex coefficient is exactly the embedding of its real part. -/
theorem ofReal_re (q : ℕ) {a : ℕ → ℝ} {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → p.Coprime q → ∀ n : ℕ, 0 < n → n.Coprime q →
      (a p:ℂ)*f n=f (p*n)+(if p ∣ n then f (n/p) else 0))
    (h₁ : f 1=1) (n : ℕ) (hn : 0<n) (hnq : n.Coprime q) : ((f n).re:ℂ)=f n := by
  have hh := conj_eq q hf h₁ n hn hnq
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im hh
    simp only [Complex.star_def,Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith

end DirichletWeylBound.HeckePrimeRecursion
