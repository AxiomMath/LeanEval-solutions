module

public import Mathlib.Data.Nat.Factorization.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.InducingConductorArithmetic

/-- If both inducing conductors would have to contain a missing exponent of `d`,
their product could not divide `q`. No cube-free assumption is needed. -/
theorem dvd_of_two_lcm {q d a b : ℕ} (hq : q ≠ 0) (hd : d ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hqa : q ∣ Nat.lcm d a)
    (hqb : q ∣ Nat.lcm d b) (hab : a * b ∣ q) : q ∣ d := by
  apply (Nat.factorization_le_iff_dvd hq hd).mp
  intro p
  have h₁ := (Nat.factorization_le_iff_dvd hq (Nat.lcm_ne_zero hd ha)).mpr hqa p
  have h₂ := (Nat.factorization_le_iff_dvd hq (Nat.lcm_ne_zero hd hb)).mpr hqb p
  have h₃ := (Nat.factorization_le_iff_dvd (mul_ne_zero ha hb) hq).mpr hab p
  rw [Nat.factorization_lcm hd ha] at h₁
  rw [Nat.factorization_lcm hd hb] at h₂
  rw [Nat.factorization_mul ha hb] at h₃
  change q.factorization p ≤ max (d.factorization p) (a.factorization p) at h₁
  change q.factorization p ≤ max (d.factorization p) (b.factorization p) at h₂
  change a.factorization p + b.factorization p ≤ q.factorization p at h₃
  omega

end DirichletWeylBound.InducingConductorArithmetic
