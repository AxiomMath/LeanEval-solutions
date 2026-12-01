module

public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCriticalLine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinCentralRegularization

open Complex EisensteinContinuation EisensteinCoefficientUniform EisensteinCriticalDomain
open scoped Topology

/-- The actual entire principal-L regularizer, composed with the doubled parameter. -/
def regularL (q : ℕ) [NeZero q] (s : ℂ) : ℂ := DirichletCharacter.LFunctionTrivChar₁ q (2*s)

/-- A neighborhood of the quadratic central point with a nonzero regularized denominator. -/
def centralDomain (q : ℕ) [NeZero q] : Set ℂ :=
  {s | 0 < s.re ∧ s ≠ 1 ∧ regularL q s ≠ 0}

theorem differentiable_regularL (q : ℕ) [NeZero q] : Differentiable ℂ (regularL q) :=
  (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).comp
    ((differentiable_const (2 : ℂ)).mul differentiable_id)

theorem isOpen_centralDomain (q : ℕ) [NeZero q] : IsOpen (centralDomain q) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_ne.inter (isOpen_ne.preimage (differentiable_regularL q).continuous))

theorem half_mem_centralDomain (q : ℕ) [NeZero q] : (1/2 : ℂ)∈centralDomain q := by
  refine ⟨by norm_num,by norm_num,?_⟩
  simpa [regularL] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q

theorem regularL_eq {q : ℕ} [NeZero q] {s : ℂ} (hs : s ≠ 1/2) :
    regularL q s = (2*s-1)*(1 : DirichletCharacter ℂ q).LFunction (2*s) := by
  have h : 2*s ≠ 1 := by intro h; apply hs; linear_combination h/2
  unfold regularL DirichletCharacter.LFunctionTrivChar₁
  rw [Function.update_of_ne h]

/-- The reciprocal L pole is removed before evaluating at the center. -/
def centralPrefactor (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  (2*(Real.pi : ℂ)^s/Gamma s)*(q : ℂ)^(-(2*s))*(2*s-1)/regularL q s

/-- Gamma recurrence has already canceled the scattering pole in this formula. -/
def centralScattering (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  (2*(Real.sqrt Real.pi : ℂ)*Gamma (s+1/2)/Gamma s)*
    ((q.totient : ℂ)/(q : ℂ)^(2*s))*riemannZeta (2*s-1)/regularL q s

theorem differentiableAt_centralPrefactor {q : ℕ} [NeZero q] {s : ℂ}
    (hs : s∈centralDomain q) : DifferentiableAt ℂ (centralPrefactor q) s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hpiPow : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ)^u) s := differentiableAt_id.const_cpow (.inl hpi)
  have hpre : DifferentiableAt ℂ (fun u : ℂ => 2*(Real.pi : ℂ)^u/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hpiPow.const_mul 2).mul (differentiable_one_div_Gamma s)
  exact ((hpre.mul (htwo.neg.const_cpow (.inl hq))).mul (htwo.sub_const 1)).div
    (differentiable_regularL q s) hs.2.2

theorem differentiableAt_centralScattering {q : ℕ} [NeZero q] {s : ℂ}
    (hs : s∈centralDomain q) : DifferentiableAt ℂ (centralScattering q) s := by
  have htwo : DifferentiableAt ℂ (fun u : ℂ => 2*u) s := (differentiableAt_const (2 : ℂ)).mul differentiableAt_id
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hgamma : DifferentiableAt ℂ (fun u : ℂ => Gamma (u+1/2)) s := by
    apply (differentiableAt_Gamma (s+1/2) ?_).comp s (differentiableAt_id.add_const _)
    intro m hm
    have he := congrArg Complex.re hm
    simp at he
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs.1]
  have hpre : DifferentiableAt ℂ
      (fun u : ℂ => (2*(Real.sqrt Real.pi : ℂ))*Gamma (u+1/2)/Gamma u) s := by
    simpa only [div_eq_mul_inv] using! (hgamma.const_mul _).mul (differentiable_one_div_Gamma s)
  have hz : 2*s-1 ≠ 1 := by intro h; apply hs.2.1; linear_combination h/2
  exact ((hpre.mul ((differentiableAt_const _).div (htwo.const_cpow (.inl hq))
    (Complex.cpow_ne_zero_iff.mpr (.inl hq)))).mul
      ((differentiableAt_riemannZeta hz).comp s (htwo.sub_const 1))).div
        (differentiable_regularL q s) hs.2.2

@[simp] theorem centralPrefactor_half (q : ℕ) [NeZero q] : centralPrefactor q (1/2) = 0 := by
  simp [centralPrefactor]

/-- The new Fourier multiplier equals the old one wherever the original quotient is regular. -/
theorem centralPrefactor_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {s : ℂ} (hs : s ≠ 1/2) : centralPrefactor q s = prefactor χ s := by
  have h2 : 2*s-1 ≠ 0 := by intro h; apply hs; linear_combination h/2
  rw [centralPrefactor,regularL_eq hs,prefactor,hχ]
  rw [mul_comm (2*s-1) ((1 : DirichletCharacter ℂ q).LFunction (2*s)),mul_div_mul_right _ _ h2]

/-- The exact Gamma functional equation cancels the principal-L pole. -/
theorem centralScattering_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2=1) {s : ℂ} (hs : s ≠ 1/2) :
    centralScattering q s = scatteringFactor χ s*riemannZeta (2*s-1) := by
  have h2 : 2*s-1 ≠ 0 := by intro h; apply hs; linear_combination h/2
  have hgamma : Gamma (s+1/2) = (s-1/2)*Gamma (s-1/2) := by
    convert Gamma_add_one (s-1/2) (sub_ne_zero.mpr hs) using 1
    congr 1
    ring
  rw [centralScattering,regularL_eq hs,hgamma,scatteringFactor]
  simp only [EisensteinScattering.squareIndicator,hχ,ite_true,one_mul]
  have he : 2*(s-1/2) = 2*s-1 := by ring
  calc
    _ = ((Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/Gamma s)*
        ((q.totient : ℂ)/(q : ℂ)^(2*s))*riemannZeta (2*s-1) * (2*s-1) /
          ((1 : DirichletCharacter ℂ q).LFunction (2*s)*(2*s-1)) := by
      rw [mul_comm ((1 : DirichletCharacter ℂ q).LFunction (2*s))]
      congr 1
      linear_combination (Real.sqrt Real.pi : ℂ)*Gamma (s-1/2)/(Gamma s)*
        ((q.totient : ℂ)/(q : ℂ)^(2*s))*riemannZeta (2*s-1)*he
    _ = _ := by rw [mul_div_mul_right _ _ h2]; ring

end DirichletWeylBound.EisensteinCentralRegularization
