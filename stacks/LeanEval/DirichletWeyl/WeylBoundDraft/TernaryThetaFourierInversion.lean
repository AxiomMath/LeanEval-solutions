module
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaFourierIntegral

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaFourierInversion
open UpperHalfPlane TernaryThetaDiagonal TernaryThetaFourierIntegral TernaryThetaPartialDerivatives

/-- The actual S-action τ↦-1/τ on the upper half plane. -/
def inverted (τ : ℍ) : ℍ := ⟨(-τ:ℂ)⁻¹,τ.im_inv_neg_coe_pos⟩

lemma inverted_eq_S (τ : ℍ) : inverted τ=ModularGroup.S • τ := (UpperHalfPlane.modular_S_smul τ).symm
lemma inverted_coe (τ : ℍ) : (inverted τ:ℂ)= -(τ:ℂ)⁻¹ := by simp [inverted]
lemma inverted_involutive (τ : ℍ) : inverted (inverted τ)=τ := by
  apply UpperHalfPlane.ext
  simp [inverted_coe]

lemma coefficient_ne_zero (τ : ℍ) (i : Fin 3) : coefficient τ i≠0 := by
  intro h
  have hh := coefficient_re_pos τ i
  rw [h,Complex.zero_re] at hh
  exact (lt_irrefl 0) hh

lemma coefficient_zero (τ : ℍ) : coefficient τ 0= -2*Real.pi*Complex.I*(τ:ℂ) := by
  rw [←Complex.re_add_im (τ:ℂ)]
  simp [coefficient]
  ring_nf
  simp [Complex.I_sq]

lemma coefficient_one (τ : ℍ) : coefficient τ 1=coefficient τ 0 := rfl
lemma coefficient_two (τ : ℍ) : coefficient τ 2=2*Real.pi*Complex.I*(star (τ:ℂ)) := by
  rw [←Complex.re_add_im (τ:ℂ)]
  simp [coefficient]
  ring_nf
  simp [Complex.I_sq]

lemma coefficient_inverted (τ : ℍ) (i : Fin 3) :
    coefficient (inverted τ) i=(4*(Real.pi:ℂ)^2)/coefficient τ i := by
  have hτ : (τ:ℂ)≠0 := τ.ne_zero
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  fin_cases i
  · change coefficient (inverted τ) 0=4*(Real.pi:ℂ)^2/coefficient τ 0
    rw [coefficient_zero,coefficient_zero,inverted_coe]
    field_simp
    simp [Complex.I_sq]
    ring
  · change coefficient (inverted τ) 1=4*(Real.pi:ℂ)^2/coefficient τ 1
    rw [coefficient_one,coefficient_one]
    rw [coefficient_zero,coefficient_zero,inverted_coe]
    field_simp
    simp [Complex.I_sq]
    ring
  · change coefficient (inverted τ) 2=4*(Real.pi:ℂ)^2/coefficient τ 2
    rw [coefficient_two,coefficient_two,inverted_coe]
    simp only [star_neg,star_inv₀]
    field_simp
    simp [Complex.I_sq]
    ring

lemma exponential_exponent (z τ : ℍ) (t : Fin 3→ℝ) (i : Fin 3) :
    (linearCoefficient z t i)^2/(4*coefficient τ i)=
      -coefficient (inverted τ) i*(diagonal z t i:ℂ)^2 := by
  rw [coefficient_inverted]
  have hA := coefficient_ne_zero τ i
  fin_cases i <;> simp [linearCoefficient]
  all_goals field_simp
  all_goals simp [Complex.I_sq]
  all_goals ring

lemma scalarTerm_diagonal (z τ : ℍ) (t : Fin 3→ℝ) :
    scalarTerm z τ.re τ.im t=Complex.exp (-∑i,coefficient τ i*(diagonal z t i:ℂ)^2) := by
  unfold scalarTerm uFactor vFactor
  rw [TernaryThetaDiagonal.quadratic_diagonal,TernaryThetaDiagonal.majorant_diagonal]
  congr 1
  simp [coefficient,Fin.sum_univ_succ]
  ring

/-- Every square root retains Mathlib's principal complex-power branch. -/
def factor (τ : ℍ) : ℂ := 2*∏i : Fin 3,((Real.pi:ℂ)/coefficient τ i)^(1/2:ℂ)

/-- Exact Fourier inversion of the genuine indefinite Gaussian, before lattice summation. -/
lemma transform_inverted (z τ : ℍ) (t : Fin 3→ℝ) :
    transform z τ t=factor τ*scalarTerm z (inverted τ).re (inverted τ).im t := by
  rw [transform_formula,Finset.prod_mul_distrib,←Complex.exp_sum]
  simp_rw [exponential_exponent]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib,←scalarTerm_diagonal]
  unfold factor
  ring

end DirichletWeylBound.TernaryThetaFourierInversion
