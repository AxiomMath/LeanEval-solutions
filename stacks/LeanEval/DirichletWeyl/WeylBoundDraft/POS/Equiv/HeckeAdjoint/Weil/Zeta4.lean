module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ

set_option maxSynthPendingDepth 3

/-!
# The eighth root of unity `ζ₄(c)` of the Weil multiplier (BLUEPRINT-POS-PHASE L6)

`zeta4 c = exp(-iπ/4)` if `c ≡ 1 (4)` and `exp(iπ/4)` otherwise (i.e. for `c ≡ 3 (4)`).
Shared by the multiplier lemma (`Multiplier.lean`, `JacobiStep.lean`) and the phase assembly
(`PhaseAssembly.lean`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv
namespace Weil

open Complex

/-- `ζ₄(c) = exp(-iπ/4)` if `c ≡ 1 (4)`, `exp(iπ/4)` otherwise. -/
def zeta4 (c : ℤ) : ℂ :=
  if c % 4 = 1 then Complex.exp (-(Real.pi / 4) * I) else Complex.exp ((Real.pi / 4) * I)

lemma zeta4_eq (c : ℤ) : zeta4 c =
    if c % 4 = 1 then Complex.exp (-(Real.pi / 4 : ℝ) * I) else Complex.exp ((Real.pi / 4 : ℝ) *
        I) := by
  unfold zeta4
  split_ifs <;> (congr 2; push_cast; ring)

lemma exp_pi_div_four_mul_zeta4_one {c : ℤ} (hc : c % 4 = 1) :
    Complex.exp ((Real.pi / 4 : ℝ) * I) * zeta4 c = 1 := by
  rw [zeta4, ite_eq_left hc, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

lemma exp_pi_div_four_mul_zeta4_three {c : ℤ} (hc : c % 4 = 3) :
    Complex.exp ((Real.pi / 4 : ℝ) * I) * zeta4 c = I := by
  rw [zeta4, ite_eq_right (by omega), ← Complex.exp_add]
  have : ((Real.pi / 4 : ℝ) : ℂ) * I + (Real.pi / 4) * I = (Real.pi / 2 : ℝ) * I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp

lemma star_exp_real_mul_I (x : ℝ) : star (Complex.exp (x * I)) = Complex.exp ((-x : ℝ) * I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

/-- `ε_b · conj(c_b) = exp(iπ/4)` for both parities (`c_b` the constant of the `S`-multiplier). -/
lemma epsOf_mul_star_cb (b : Bool) :
    epsOf b * star (cb b) = Complex.exp ((Real.pi / 4 : ℝ) * I) := by
  cases b
  · simp only [epsOf, cb, Bool.false_eq_true, ↓reduceIte, one_mul, star_exp_real_mul_I]
    congr 2; ring_nf
  · simp only [epsOf, cb, ↓reduceIte, star_exp_real_mul_I]
    have h : Complex.exp ((Real.pi / 4 : ℝ) * I) =
        Complex.exp ((Real.pi : ℝ) * I) * Complex.exp ((-(3 * Real.pi / 4) : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h, Complex.exp_pi_mul_I]

end Weil
end DirichletWeylBound.POS.Equiv
