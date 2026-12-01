module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCoefficientUniform

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinFrequencyAmplitude

open Complex EisensteinResidueSums EisensteinNonzeroLSeries EisensteinNonzeroQuotient
open EisensteinCoefficientUniform

/-- The frozen finite divisor polynomial has polynomial growth on every left-bounded spectral strip. -/
theorem divisorPolynomial_bound {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q)
    (n : ℤ) {z : ℂ} (k : ℕ) (hz : (1-z).re ≤ k) :
    ‖divisorPolynomial θ n z‖ ≤ (q : ℝ)*|(n : ℝ)|^(k+1) := by
  unfold divisorPolynomial
  apply (norm_sum_le _ _).trans
  calc
    (∑ ell ∈ n.natAbs.divisors, ‖(ell : ℂ)^(1-z)*gaussTransform θ (n/(ell : ℤ))‖) ≤
        ∑ _ell ∈ n.natAbs.divisors, (q : ℝ)*|(n : ℝ)|^k := by
      apply Finset.sum_le_sum
      intro ell hell
      have he : (0 : ℝ) < ell := by exact_mod_cast Nat.pos_of_mem_divisors hell
      have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast Nat.pos_of_mem_divisors hell
      have hen : (ell : ℝ) ≤ |(n : ℝ)| := by
        have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hell))
          (Nat.dvd_of_mem_divisors hell)
        have hh : (ell : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast h
        simpa using hh
      have hp : ‖(ell : ℂ)^(1-z)‖ ≤ |(n : ℝ)|^k := by
        rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos he]
        apply (Real.rpow_le_rpow_of_exponent_le he1 hz).trans
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ he.le hen k
      rw [norm_mul]
      exact (mul_le_mul hp (norm_gaussTransform_le θ _) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    _ = (n.natAbs.divisors.card : ℝ)*((q : ℝ)*|(n : ℝ)|^k) := by simp
    _ ≤ (n.natAbs : ℝ)*((q : ℝ)*|(n : ℝ)|^k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n.natAbs) (by positivity)
    _ = _ := by simp [pow_succ]; ring

/-- The frequency-dependent scalar multiplying the radial Fourier-Bessel profile. -/
def amplitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ) : ℂ :=
  prefactor χ s * divisorPolynomial (χ^2) n (2*s) * ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)

/-- Polynomial frequency growth only needs a compact bound for the actual spectral prefactor. -/
theorem compact_amplitude_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hpre : ContinuousOn (prefactor χ) K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, n ≠ 0 → ∀ s∈K,
      ‖amplitude χ n s‖ ≤ D*|(n : ℝ)|^k := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image hpre.norm
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  refine ⟨max C 1*(q : ℝ),by positivity,⌈2*R⌉₊+1+⌈R⌉₊,?_⟩
  intro n hn s hs
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hsr : |(s-1/2).re| ≤ R := hR ⟨s,hs,rfl⟩
  have hz : (1-2*s).re ≤ (⌈2*R⌉₊ : ℝ) := by
    have hc := Nat.le_ceil (2*R)
    have hsr0 : |s.re-1/2| ≤ R := by simpa using hsr
    have hlow := neg_le_abs (s.re-1/2)
    simp
    linarith
  have hpoly := divisorPolynomial_bound (χ^2) n ⌈2*R⌉₊ hz
  have hp : ‖((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)‖ ≤ |(n : ℝ)|^⌈R⌉₊ := by
    rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hnR),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    exact ((le_abs_self _).trans hsr).trans (Nat.le_ceil R)
  have hpre' : ‖prefactor χ s‖ ≤ max C 1 := (hC ⟨s,hs,rfl⟩).trans (le_max_left _ _)
  rw [amplitude]
  simp only [norm_mul]
  calc
    _ ≤ max C 1*((q : ℝ)*|(n : ℝ)|^(⌈2*R⌉₊+1))*|(n : ℝ)|^⌈R⌉₊ := by gcongr
    _ = _ := by rw [pow_add]; ring

end DirichletWeylBound.EisensteinFrequencyAmplitude
