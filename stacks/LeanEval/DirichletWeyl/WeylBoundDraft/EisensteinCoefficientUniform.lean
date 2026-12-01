module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinNonzeroQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKFourierDecay

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCoefficientUniform

open Complex EisensteinResidueSums EisensteinNonzeroLSeries EisensteinNonzeroQuotient
open scoped Topology

/-- The open half-plane on which every continued nonzero coefficient is holomorphic. -/
def spectralDomain : Set ℂ := {s | 1/2 < s.re}

theorem isOpen_spectralDomain : IsOpen spectralDomain :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The complete Gauss transform has the elementary bound q, uniformly in its signed frequency. -/
theorem norm_gaussTransform_le {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q) (m : ℤ) :
    ‖gaussTransform θ m‖ ≤ (q : ℝ) := by
  apply (norm_sum_le _ _).trans
  calc
    (∑ a : ZMod q, ‖θ a*ZMod.stdAddChar ((m : ZMod q)*a)‖) ≤ ∑ _a : ZMod q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      simpa only [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one] using
        DirichletCharacter.norm_le_one θ a
    _ = _ := by simp

/-- In Re(z)>=1 the exact finite divisor polynomial is at most q*|n|. -/
theorem norm_divisorPolynomial_le {q : ℕ} [NeZero q] (θ : DirichletCharacter ℂ q)
    (n : ℤ) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖divisorPolynomial θ n z‖ ≤ (q : ℝ)*|(n : ℝ)| := by
  unfold divisorPolynomial
  apply (norm_sum_le _ _).trans
  calc
    (∑ ell ∈ n.natAbs.divisors, ‖(ell : ℂ)^(1-z)*gaussTransform θ (n/(ell : ℤ))‖) ≤
        ∑ _ell ∈ n.natAbs.divisors, (q : ℝ) := by
      apply Finset.sum_le_sum
      intro ell hell
      have he : (0 : ℝ) < ell := by exact_mod_cast Nat.pos_of_mem_divisors hell
      have he1 : (1 : ℝ) ≤ ell := by exact_mod_cast Nat.pos_of_mem_divisors hell
      have hp : ‖(ell : ℂ)^(1-z)‖ ≤ 1 := by
        rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos he]
        have h := Real.rpow_le_rpow_of_exponent_le he1 (show (1-z).re ≤ 0 by simp; linarith)
        simpa only [Real.rpow_zero] using h
      rw [norm_mul]
      exact (mul_le_mul hp (norm_gaussTransform_le θ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (n.natAbs.divisors.card : ℝ)*(q : ℝ) := by simp
    _ ≤ (n.natAbs : ℝ)*(q : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n.natAbs) (Nat.cast_nonneg q)
    _ = _ := by simp [mul_comm]

/-- All frequency-independent spectral factors are grouped into one continuous multiplier. -/
def prefactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  (2*(Real.pi : ℂ)^s/Gamma s)*(q : ℂ)^(-(2*s))/(χ^2).LFunction (2*s)

theorem differentiableAt_prefactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (prefactor χ) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hpiPow : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ)^u) s :=
    differentiableAt_id.const_cpow (.inl hpi)
  have hpre : DifferentiableAt ℂ (fun u : ℂ => 2*(Real.pi : ℂ)^u/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hpiPow.const_mul 2).mul (differentiable_one_div_Gamma s)
  have hne : 2*s ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hL := (DirichletCharacter.differentiableAt_LFunction (χ^2) (2*s) (.inl hne)).comp s htwo
  exact (hpre.mul (htwo.neg.const_cpow (.inl hq))).div hL (denominator_ne_zero χ hs)

theorem continuousOn_prefactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ContinuousOn (prefactor χ) spectralDomain :=
  fun _s hs => (differentiableAt_prefactor χ hs).continuousAt.continuousWithinAt

theorem coefficientExtension_factor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℤ) (y : ℝ) (s : ℂ) :
    coefficientExtension χ n y s = prefactor χ s * divisorPolynomial (χ^2) n (2*s) *
      ((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)*(Real.sqrt y : ℂ)*
      BesselK.K (s-1/2) (2*Real.pi*|(n : ℝ)| * y) := by
  unfold coefficientExtension prefactor arithmeticFactor
  ring

/-- Compact spectral sets and bounded positive heights admit one polynomial-exponential bound. -/
theorem compact_coefficient_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : ∀ s∈K, 1/2 < s.re)
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ k : ℕ, ∀ n : ℤ, n ≠ 0 → ∀ s∈K, ∀ y∈Set.Icc a b,
      ‖coefficientExtension χ n y s‖ ≤ D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image ((continuousOn_prefactor χ).mono (fun s hs => hKs s hs)).norm
  obtain ⟨R,hR⟩ := hK.bddAbove_image (show ContinuousOn (fun s : ℂ => |(s-1/2).re|) K by fun_prop)
  obtain ⟨B,hB,hBK⟩ := BesselKFourierDecay.norm_K_exp_decay (by positivity : 0 < 2*Real.pi*a) R
  refine ⟨max C 1*(q : ℝ)*Real.sqrt b*B,by positivity,⌈R⌉₊+1,?_⟩
  intro n hn s hs y hy
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn1 : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hsr : |(s-1/2).re| ≤ R := hR ⟨s,hs,rfl⟩
  have hpre : ‖prefactor χ s‖ ≤ max C 1 := (hC ⟨s,hs,rfl⟩).trans (le_max_left _ _)
  have hpoly := norm_divisorPolynomial_le (χ^2) n (z := 2*s) (by simp; linarith [hKs s hs])
  have hp : ‖((|(n : ℝ)| : ℝ) : ℂ)^(s-1/2)‖ ≤ |(n : ℝ)|^⌈R⌉₊ := by
    rw [norm_cpow_eq_rpow_re_of_pos (abs_pos.mpr hnR),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    exact ((le_abs_self _).trans hsr).trans (Nat.le_ceil R)
  have hsq : ‖(Real.sqrt y : ℂ)‖ ≤ Real.sqrt b := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg y)] using Real.sqrt_le_sqrt hy.2
  have harg : 2*Real.pi*a ≤ 2*Real.pi*|(n : ℝ)| * y := by
    have hy0 : 0 ≤ y := (ha.trans_le hy.1).le
    calc
      _ ≤ 2*Real.pi*y := mul_le_mul_of_nonneg_left hy.1 (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn1 hy0) (show 0 ≤ 2*Real.pi by positivity)]
  have hk := hBK (2*Real.pi*|(n : ℝ)| * y) harg (s-1/2) hsr
  have hex : Real.exp (-(2*Real.pi*|(n : ℝ)| * y)/2) ≤ Real.exp (-(Real.pi*a)*|(n : ℝ)|) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hy.1 (mul_nonneg Real.pi_pos.le (abs_nonneg (n : ℝ)))]
  have hk' := hk.trans (mul_le_mul_of_nonneg_left hex hB)
  rw [coefficientExtension_factor]
  simp only [norm_mul]
  calc
    _ ≤ max C 1*((q : ℝ)*|(n : ℝ)|)*|(n : ℝ)|^⌈R⌉₊*Real.sqrt b*
        (B*Real.exp (-(Real.pi*a)*|(n : ℝ)|)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- The zero mode is omitted from this series and supplied later by the scattering formula. -/
def nonzeroTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℤ) (s : ℂ)
    (p : ℝ × ℝ) : ℂ :=
  if n = 0 then 0 else coefficientExtension χ n p.2 s * PoincareFourier.phase ((n : ℝ)*p.1)

/-- One summable signed-index majorant is uniform in every real horizontal coordinate. -/
theorem compact_majorant {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {K : Set ℂ} (hK : IsCompact K) (hKs : ∀ s∈K, 1/2 < s.re)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ M : ℤ → ℝ, Summable M ∧ ∀ n s, s∈K → ∀ x y, y∈Set.Icc a b →
      ‖nonzeroTerm χ n s (x,y)‖ ≤ M n := by
  obtain ⟨D,hD,k,hbound⟩ := compact_coefficient_bound χ hK hKs ha hab
  refine ⟨fun n => D*|(n : ℝ)|^k*Real.exp (-(Real.pi*a)*|(n : ℝ)|),?_,?_⟩
  · simpa only [mul_assoc] using (BesselKFourierDecay.summable_int_pow_mul_exp k
      (by positivity : 0 < Real.pi*a)).mul_left D
  intro n s hs x y hy
  by_cases hn : n = 0
  · simp only [nonzeroTerm,hn,ite_true,norm_zero]
    positivity
  · simpa only [nonzeroTerm,ite_eq_right hn,norm_mul,PoincareFourier.norm_phase,mul_one] using
      hbound n hn s hs y hy

end DirichletWeylBound.EisensteinCoefficientUniform
