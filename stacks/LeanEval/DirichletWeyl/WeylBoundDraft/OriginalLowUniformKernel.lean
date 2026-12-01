module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LowSeedUniformPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGramModulusLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalLowUniformKernel
open Real MeasureTheory OriginalKLLowTest UniversalKernelCubicBound

/-- The actual low-profile cubic-kernel constant grows at most as T^10, uniformly in T. -/
theorem exists_constant : ∃ K : ℝ, 0<K ∧ ∀ T : ℝ, ∀ hT : 1≤T,
    ∃ C : ℝ, 0≤C ∧
      (∀ r:ℝ, ‖profile T (lt_of_lt_of_le zero_lt_one hT) r‖≤C*exp r) ∧
      constant (profile T (lt_of_lt_of_le zero_lt_one hT)) C≤K*T^10 := by
  obtain ⟨A,hA,hb⟩ := LowSeedUniformPolynomial.bound
  let J : ℝ := ∫u:ℝ,horizontal u
  have hJ : 0≤J := integral_nonneg horizontal_nonneg
  refine ⟨A^2*(J+1),by positivity,?_⟩
  intro T hT
  have hT0 : 0<T := zero_lt_one.trans_le hT
  obtain ⟨he,hm⟩ := hb T hT
  refine ⟨A*T^5,by positivity,he,?_⟩
  change (A*T^5)*(∫r:ℝ,momentDensity (profile T hT0) r)*J≤_
  have hm' : (∫r:ℝ,momentDensity (profile T hT0) r)≤A*T^5 := hm
  calc
    _ ≤ (A*T^5)*(A*T^5)*J := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (by positivity)) hJ
    _ ≤ (A*T^5)*(A*T^5)*(J+1) := by gcongr; linarith
    _ = _ := by ring

/-- Uniform actual geometric-kernel bound, with no exponential-in-T constants hidden. -/
theorem norm_value : ∃ K : ℝ, 0<K ∧ ∀ T : ℝ, 1≤T → ∀ X : ℝ, 0<X →
    ‖CommonSeedUniversalKernel.value (seed T) (seed T) X‖≤K*T^10*X^3 := by
  obtain ⟨K,hK,hb⟩ := exists_constant
  refine ⟨K,hK,?_⟩
  intro T hT X hX
  have hT0 : 0<T := zero_lt_one.trans_le hT
  obtain ⟨C,hC,hg,hbC⟩ := hb T hT
  rw [seed_eq T hT0]
  exact (norm_value_le (profile T hT0) (profile T hT0)
    (LowTestSeedExponential.integrable_moment T hT0) hX hg).trans
    (mul_le_mul_of_nonneg_right hbC (by positivity))

/-- The actual low-test modulus summand has a uniform polynomial reciprocal-square majorant. -/
theorem norm_term : ∃ K : ℝ, 0<K ∧ ∀ T : ℝ, 1≤T →
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n m : ℕ), 0<n → 0<m → ∀ r:ℕ+,
      ‖OriginalGramModulusLimit.term χ n m (seed T) (seed T) r‖≤
        K*T^10*((n:ℝ)*m)/((q*r.val:ℕ):ℝ)^2 := by
  obtain ⟨K,hK,hb⟩ := exists_constant
  refine ⟨K,hK,?_⟩
  intro T hT q hq χ n m hn hm r
  have hT0 : 0<T := zero_lt_one.trans_le hT
  obtain ⟨C,hC,hg,hbC⟩ := hb T hT
  rw [seed_eq T hT0]
  have h := OriginalGramCubicBound.norm_term_le (profile T hT0) (profile T hT0)
    (LowTestSeedExponential.integrable_moment T hT0) hC hg n m hn hm χ r
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbC (by positivity)) (sq_nonneg _))

end DirichletWeylBound.OriginalLowUniformKernel
