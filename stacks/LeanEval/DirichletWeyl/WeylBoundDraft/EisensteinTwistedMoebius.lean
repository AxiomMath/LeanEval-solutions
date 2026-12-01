module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinTwistedMoebius

open Complex ArithmeticFunction

/-- The actual character sequence, with the conventional zero arithmetic-function term. -/
@[expose] def characterAF {q : ℕ} (θ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n => θ (n : ZMod q))

theorem characterAF_apply {q : ℕ} (θ : DirichletCharacter ℂ q) {n : ℕ} (hn : n ≠ 0) :
    characterAF θ n = θ (n : ZMod q) := by
  change (if n = 0 then 0 else θ (n : ZMod q)) = _
  exact ite_eq_right hn

/-- Pointwise Mobius times theta, without any primitive-character assumption. -/
@[expose] def mobiusTwist {q : ℕ} (θ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  ⟨fun n => (moebius n : ℂ)*θ (n : ZMod q), by simp⟩

theorem mobiusTwist_apply {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℕ) :
    mobiusTwist θ n = (moebius n : ℂ)*θ (n : ZMod q) := rfl

/-- Actual Dirichlet convolution, proved from the complete multiplicativity of theta. -/
theorem mobiusTwist_convolution {q : ℕ} (θ : DirichletCharacter ℂ q) :
    mobiusTwist θ * characterAF θ = 1 := by
  ext r
  by_cases hr : r = 0
  · subst r; simp
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => mobiusTwist θ a*characterAF θ b)]
  have he : (∑ k ∈ r.divisors, mobiusTwist θ k*characterAF θ (r/k)) =
      θ (r : ZMod q)*∑ k ∈ r.divisors, (moebius k : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk0 := Nat.pos_of_mem_divisors hk
    have hkr := Nat.dvd_of_mem_divisors hk
    have hrk : r/k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) hkr) hk0).ne'
    rw [mobiusTwist_apply,characterAF_apply θ hrk,mul_assoc,← map_mul,← Nat.cast_mul,
      Nat.mul_div_cancel' hkr,mul_comm]
  rw [he]
  have hm : (∑ k ∈ r.divisors, (moebius k : ℂ)) = if r = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℂ => f r)
      (coe_moebius_mul_coe_zeta (R := ℂ))
    simpa only [coe_mul_zeta_apply,intCoe_apply,one_apply] using h
  rw [hm,one_apply]
  by_cases h : r = 1
  · subst r; simp
  · rw [ite_eq_right h,mul_zero]

/-- Uniform boundedness of the Mobius-twisted coefficients. -/
theorem norm_mobiusTwist_le_one {q : ℕ} (θ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖mobiusTwist θ n‖ ≤ 1 := by
  rw [mobiusTwist_apply,norm_mul]
  have hm : ‖(moebius n : ℂ)‖ ≤ 1 := by
    rcases moebius_eq_or n with h | h | h <;> simp [h]
  have ht := DirichletCharacter.norm_le_one θ (n : ZMod q)
  simpa only [one_mul] using mul_le_mul hm ht (norm_nonneg _) zero_le_one

theorem mobiusTwist_summable {q : ℕ} (θ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (mobiusTwist θ) z :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _hn => norm_mobiusTwist_le_one θ n) hz

theorem characterAF_summable {q : ℕ} (θ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (characterAF θ) z := by
  apply (LSeriesSummable_congr z (fun {n} hn => characterAF_apply θ hn)).mpr
  exact DirichletCharacter.LSeriesSummable_of_one_lt_re θ hz

theorem characterAF_LSeries {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    LSeries (characterAF θ) z = θ.LFunction z := by
  rw [DirichletCharacter.LFunction_eq_LSeries θ hz]
  apply LSeries_congr
  intro n hn
  exact characterAF_apply θ hn

/-- The continued Dirichlet L-function is the genuine nonzero denominator here. -/
theorem LFunction_ne_zero {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    θ.LFunction z ≠ 0 := by
  rw [DirichletCharacter.LFunction_eq_LSeries θ hz]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re θ hz

/-- No Euler-product or reciprocity assumption: the inverse follows from proved convolution. -/
theorem mobiusTwist_LSeries {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) {z : ℂ} (hz : 1 < z.re) :
    LSeries (mobiusTwist θ) z = 1/θ.LFunction z := by
  apply (eq_div_iff (LFunction_ne_zero θ hz)).mpr
  rw [← characterAF_LSeries θ hz,← ArithmeticFunction.LSeries_mul'
    (mobiusTwist_summable θ hz) (characterAF_summable θ hz),mobiusTwist_convolution]
  change LSeries LSeries.delta z = 1
  exact congrFun LSeries_delta z

end DirichletWeylBound.EisensteinTwistedMoebius
