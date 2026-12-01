module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.WordJ
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Zeta4
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L6-J: the Jacobi / `ζ₄` recursion step of the multiplier lemma WM

(BLUEPRINT-POS-PHASE §4, L6, bullet "sign/Jacobi bookkeeping";.)

Setting: `g = Tᵏ S g₁`, `g₁ = [[a₁,b₁],[c₁,d₁]] ∈ SL₂(ℤ)`, hence `g = [[k a₁ - c₁, k b₁ - d₁],[a₁, b₁]]`,
i.e. `c = a₁`, `d = b₁`.  WM asserts, for `g` and `g₁`, the closed form
`… = r · ε_b · J(d ∣ |c|) · ζ₄(c) · (c σ + d)^{±1/2}`.  One induction step multiplies the right side for `g₁`
by the κ-step factor `exp(iπ/4 · χ₄(c c₁))` (L6-K, from `1 + i^m = √2 · exp(iπ χ₄(m)/4)`), the new `S`-factor
`cb b` (WordJ.lean) and the wrap sign `s` of the principal square roots
(`τ₁^{h} (c₁σ+d₁)^{h} = s (cσ+d)^{h}`; `s = -1` iff `c₁ > 0` and `c < 0`, L6-W), and the parity bookkeeping
`ε_b` (`kapEps` carries `ε` for even `#S`, i.e. it flips once per step).  Net **scalar identity**
(`jacobiStep`, verified numerically on 3948 random `SL₂(ℤ)` pairs, `scripts/weil_lean/jacobi_step.py`):

`κStep(a₁ c₁) · cb b · s · J(d₁ ∣ |c₁|) · ζ₄(c₁) = ε_b · J(b₁ ∣ |a₁|) · ζ₄(a₁)`,  `s = if 0 < c₁ ∧ a₁ < 0 then -1 else 1`.

Since `cb true = ε_true · cb false`, the identity does not depend on `b`.
Hypotheses: `a₁ d₁ - b₁ c₁ = 1`, `a₁`, `c₁` odd.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv

namespace Weil

open Complex

/-- The κ-step factor `exp(iπ/4 · χ₄(m))` (`1 + i^m = √2 · κStep m` for odd `m`). -/
def kapStep (m : ℤ) : ℂ := Complex.exp (((Real.pi / 4 : ℝ) * (ZMod.χ₄ (m : ZMod 4) : ℤ) : ℝ) * Complex.I)

lemma kapStep_eq (m : ℤ) :
    kapStep m = Complex.exp (Complex.I * (Real.pi / 4) * (ZMod.χ₄ (m : ZMod 4) : ℂ)) := by
  unfold kapStep
  congr 1; push_cast; ring

/-! ### Integer part: Jacobi symbols -/

private lemma eq_mul_of_mul_eq {x y χ : ℤ} (hχ : χ = 1 ∨ χ = -1) (h : x * y = χ) : x = χ * y := by
  rcases hχ with rfl | rfl
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · have h' : x * (-y) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> omega

private lemma chi4_pm {n : ℕ} (hn : Odd n) :
    ZMod.χ₄ (n : ZMod 4) = 1 ∨ ZMod.χ₄ (n : ZMod 4) = -1 := by
  have := ZMod.χ₄_nat_eq_if_mod_four n
  have h2 : n % 2 = 1 := Nat.odd_iff.mp hn
  rw [this]; split_ifs <;> simp_all

/-- Jacobi bookkeeping: `J(b₁ ∣ |a₁|)` in terms of `J(d₁ ∣ |c₁|)`. -/
lemma jacobi_step_int {a1 b1 c1 d1 : ℤ} (h : a1 * d1 - b1 * c1 = 1) (ha : Odd a1) (hc : Odd c1) :
    jacobiSym b1 a1.natAbs =
      (ZMod.χ₄ (a1.natAbs : ℤ) * (if c1 < 0 then ZMod.χ₄ (a1.natAbs : ℤ) else 1) *
        (if a1.natAbs % 4 = 3 ∧ c1.natAbs % 4 = 3 then -1 else 1) *
        (if a1 < 0 then ZMod.χ₄ (c1.natAbs : ℤ) else 1)) * jacobiSym d1 c1.natAbs := by
  have hA : Odd a1.natAbs := Int.natAbs_odd.mpr ha
  have hC : Odd c1.natAbs := Int.natAbs_odd.mpr hc
  have hχA := chi4_pm hA
  have hχC := chi4_pm hC
  simp only [Int.cast_natCast] at *
  -- (v)
  have v : jacobiSym d1 c1.natAbs = jacobiSym a1 c1.natAbs := by
    obtain ⟨k, hk⟩ : (c1.natAbs : ℤ) ∣ c1 := Int.natAbs_dvd.mpr dvd_rfl
    have e : a1 * d1 % (c1.natAbs : ℤ) = 1 % (c1.natAbs : ℤ) := by
      have : a1 * d1 = 1 + (c1.natAbs : ℤ) * (k * b1) := by rw [← mul_assoc, ← hk]; linarith
      rw [this, Int.add_mul_emod_self_left]
    have : jacobiSym a1 c1.natAbs * jacobiSym d1 c1.natAbs = 1 := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' e, jacobiSym.one_left]
    have := eq_mul_of_mul_eq (x := jacobiSym d1 c1.natAbs) (y := jacobiSym a1 c1.natAbs) (Or.inl rfl)
      (by rw [mul_comm]; exact this)
    simpa using this
  -- (i)
  have i : jacobiSym b1 a1.natAbs = ZMod.χ₄ (a1.natAbs : ZMod 4) * jacobiSym c1 a1.natAbs := by
    obtain ⟨k, hk⟩ : (a1.natAbs : ℤ) ∣ a1 := Int.natAbs_dvd.mpr dvd_rfl
    have e : b1 * c1 % (a1.natAbs : ℤ) = (-1) % (a1.natAbs : ℤ) := by
      have : b1 * c1 = -1 + (a1.natAbs : ℤ) * (k * d1) := by rw [← mul_assoc, ← hk]; linarith
      rw [this, Int.add_mul_emod_self_left]
    have : jacobiSym b1 a1.natAbs * jacobiSym c1 a1.natAbs = ZMod.χ₄ (a1.natAbs : ZMod 4) := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' e, jacobiSym.at_neg_one hA]
    exact eq_mul_of_mul_eq hχA this
  -- (ii)
  have ii : jacobiSym c1 a1.natAbs =
      (if c1 < 0 then ZMod.χ₄ (a1.natAbs : ZMod 4) else 1) * jacobiSym (c1.natAbs : ℤ) a1.natAbs := by
    split_ifs with hneg
    · have : c1 = -(c1.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      exact jacobiSym.neg _ hA
    · have : c1 = (c1.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      simp
  -- (iii)
  have iii : jacobiSym (c1.natAbs : ℤ) a1.natAbs =
      (if a1.natAbs % 4 = 3 ∧ c1.natAbs % 4 = 3 then -1 else 1) * jacobiSym (a1.natAbs : ℤ) c1.natAbs := by
    have := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hA) (Nat.odd_iff.mp hC)
    split_ifs at this ⊢ <;> simp_all <;> linarith
  -- (iv)
  have iv : jacobiSym a1 c1.natAbs =
      (if a1 < 0 then ZMod.χ₄ (c1.natAbs : ZMod 4) else 1) * jacobiSym (a1.natAbs : ℤ) c1.natAbs := by
    split_ifs with hneg
    · have : a1 = -(a1.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      exact jacobiSym.neg _ hC
    · have : a1 = (a1.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      simp
  have iv' : jacobiSym (a1.natAbs : ℤ) c1.natAbs =
      (if a1 < 0 then ZMod.χ₄ (c1.natAbs : ZMod 4) else 1) * jacobiSym a1 c1.natAbs := by
    rw [iv]
    split_ifs
    · rcases hχC with h1 | h1 <;> rw [h1] <;> ring
    · ring
  rw [i, ii, iii, iv', v]
  ring

/-! ### Root-of-unity part -/

/-- `ζ = e^{iπ/4}`. -/
private abbrev z8 : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

private lemma z8_pow4 : z8 ^ 4 = -1 := by
  rw [← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * Complex.I) = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

private lemma z8_inv : Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) = -z8 ^ 3 := by
  have h : z8 * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have h4 := z8_pow4
  linear_combination (-z8 ^ 3) * h + Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) * h4

private lemma zeta4_one {c : ℤ} (h : c % 4 = 1) : zeta4 c = -z8 ^ 3 := by
  rw [zeta4_eq, if_pos h, z8_inv]

private lemma zeta4_three {c : ℤ} (h : c % 4 = 3) : zeta4 c = z8 := by
  rw [zeta4_eq, if_neg (by omega)]

private lemma chi4_val {m : ℤ} (h : m % 2 = 1) :
    (ZMod.χ₄ (m : ZMod 4) : ℤ) = if m % 4 = 1 then 1 else -1 := by
  rw [ZMod.χ₄_int_eq_if_mod_four]
  split_ifs <;> omega

private lemma kapStep_one {m : ℤ} (h : m % 4 = 1) : kapStep m = z8 := by
  rw [kapStep, chi4_val (by omega), if_pos h]; simp only [Int.cast_one, mul_one]

private lemma kapStep_three {m : ℤ} (h : m % 4 = 3) : kapStep m = -z8 ^ 3 := by
  rw [kapStep, chi4_val (by omega), if_neg (by omega), ← z8_inv]; push_cast; ring_nf

private lemma cb_false : cb false = -z8 ^ 3 := by
  rw [cb, if_neg (by simp), ← z8_inv]; push_cast; rfl

private lemma cb_true : cb true = z8 ^ 3 := by
  rw [cb, if_pos rfl]
  have : ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I + (-(Real.pi / 4 : ℝ)) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, z8_inv]
  ring

private lemma jacobi_pm {d1 c1 a1 b1 : ℤ} (h : a1 * d1 - b1 * c1 = 1) :
    jacobiSym d1 c1.natAbs = 1 ∨ jacobiSym d1 c1.natAbs = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  have : IsCoprime d1 c1 := ⟨a1, -b1, by linarith⟩
  have h2 := Int.isCoprime_iff_gcd_eq_one.mp this
  simpa [Int.gcd, Int.natAbs_abs] using h2

-- 32-way case split closed by `ring_nf`; needs more than the default budget.
set_option maxHeartbeats 400000 in
/-- The finite check: root-of-unity part, as a function of the residues and signs. -/
private lemma step_cases {a1 c1 x : ℤ} (hx : x = 1 ∨ x = -1) (h2a : a1 % 2 = 1) (h2c : c1 % 2 = 1) :
    kapStep (a1 * c1) * cb false * (if 0 < c1 ∧ a1 < 0 then -1 else 1) * ((x : ℤ) : ℂ) * zeta4 c1 =
      ((((ZMod.χ₄ ((a1.natAbs : ℤ) : ZMod 4) : ℤ) * (if c1 < 0 then (ZMod.χ₄ ((a1.natAbs : ℤ) : ZMod 4) : ℤ) else 1) *
        (if a1.natAbs % 4 = 3 ∧ c1.natAbs % 4 = 3 then -1 else 1) *
        (if a1 < 0 then (ZMod.χ₄ ((c1.natAbs : ℤ) : ZMod 4) : ℤ) else 1)) * x : ℤ) : ℂ) * zeta4 a1 := by
  have hAc : (a1.natAbs : ℤ) % 2 = 1 := by omega
  have hCc : (c1.natAbs : ℤ) % 2 = 1 := by omega
  simp only [chi4_val hAc, chi4_val hCc]
  have h4 := z8_pow4
  have hmul : ((a1 % 4 = 1 ∧ c1 % 4 = 1) → (a1 * c1) % 4 = 1) ∧ ((a1 % 4 = 3 ∧ c1 % 4 = 3) → (a1 * c1) % 4 = 1) ∧
      ((a1 % 4 = 1 ∧ c1 % 4 = 3) → (a1 * c1) % 4 = 3) ∧ ((a1 % 4 = 3 ∧ c1 % 4 = 1) → (a1 * c1) % 4 = 3) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> rw [Int.mul_emod, h1, h2] <;> norm_num
  have kS : kapStep (a1 * c1) = if (a1 * c1) % 4 = 1 then z8 else -z8 ^ 3 := by
    split_ifs with hh
    · exact kapStep_one hh
    · exact kapStep_three (by omega)
  have zS : ∀ k : ℤ, k % 2 = 1 → zeta4 k = if k % 4 = 1 then -z8 ^ 3 else z8 := by
    intro k hk; split_ifs with hh
    · exact zeta4_one hh
    · exact zeta4_three (by omega)
  rw [kS, zS _ h2a, zS _ h2c]
  have ha4 : a1 % 4 = 1 ∨ a1 % 4 = 3 := by omega
  have hc4 : c1 % 4 = 1 ∨ c1 % 4 = 3 := by omega
  have h5 : z8 ^ 5 = -z8 := by linear_combination z8 * h4
  have h6 : z8 ^ 6 = -z8 ^ 2 := by linear_combination z8 ^ 2 * h4
  have h7 : z8 ^ 7 = -z8 ^ 3 := by linear_combination z8 ^ 3 * h4
  have h8 : z8 ^ 8 = 1 := by linear_combination (z8 ^ 4 - 1) * h4
  have h9 : z8 ^ 9 = z8 := by linear_combination (z8 ^ 5 - z8) * h4
  have h10 : z8 ^ 10 = z8 ^ 2 := by linear_combination (z8 ^ 6 - z8 ^ 2) * h4
  have h11 : z8 ^ 11 = z8 ^ 3 := by linear_combination (z8 ^ 7 - z8 ^ 3) * h4
  have h12 : z8 ^ 12 = -1 := by linear_combination (z8 ^ 8 - z8 ^ 4 + 1) * h4
  clear kS zS
  rw [cb_false]
  clear hAc hCc
  generalize z8 = ζ at *
  rcases hx with hx | hx <;> subst hx <;>
  rcases ha4 with h1 | h1 <;> rcases hc4 with h2 | h2 <;>
  rcases lt_or_ge a1 0 with h3 | h3 <;> rcases lt_or_ge c1 0 with h4' | h4' <;>
  simp (disch := omega) only [if_pos, if_neg] <;> push_cast <;> ring_nf <;>
  simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> ring_nf

/-- **The Jacobi / `ζ₄` recursion step of WM.**  For `g₁ = [[a₁,b₁],[c₁,d₁]] ∈ SL₂(ℤ)` with `a₁, c₁` odd and
`g = Tᵏ S g₁` (so `c = a₁`, `d = b₁`):
`κStep(a₁ c₁) · cb b · s · J(d₁ ∣ |c₁|) · ζ₄(c₁) = ε_b · J(b₁ ∣ |a₁|) · ζ₄(a₁)`,
where `s = -1` iff `c₁ > 0` and `a₁ < 0` is the wrap sign of the principal square roots. -/
theorem jacobiStep (b : Bool) {a1 b1 c1 d1 : ℤ} (h : a1 * d1 - b1 * c1 = 1) (ha : Odd a1) (hc : Odd c1) :
    kapStep (a1 * c1) * cb b * (if 0 < c1 ∧ a1 < 0 then -1 else 1) *
        (jacobiSym d1 c1.natAbs : ℂ) * zeta4 c1 =
      epsOf b * (jacobiSym b1 a1.natAbs : ℂ) * zeta4 a1 := by
  have hJ := jacobi_step_int h ha hc
  rw [hJ]
  have hx := jacobi_pm h
  have h2a : a1 % 2 = 1 := Int.odd_iff.mp ha
  have h2c : c1 % 2 = 1 := Int.odd_iff.mp hc
  have := step_cases hx h2a h2c
  have e : cb b = epsOf b * cb false := by
    cases b <;> simp [epsOf, cb_false, cb_true, z8_pow4]
  simp only [Int.cast_natCast] at this ⊢
  rw [e]
  linear_combination (epsOf b) * this

end Weil
end DirichletWeylBound.POS.Equiv
