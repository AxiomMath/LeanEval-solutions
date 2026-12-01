module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortUniformRadial
open Complex Set CoupledPoissonWeight CoupledPoissonDomination ShortDyadicWeight
open scoped ContDiff

lemma jConstant_inv_bound {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    BesselTransformSmooth.jDerivativeConstant R⁻¹ k ≤ BesselTransformSmooth.jDerivativeConstant 1 k*R^k := by
  unfold BesselTransformSmooth.jDerivativeConstant
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  simp only [one_pow,div_one,inv_pow,div_inv_eq_mul]
  gcongr
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

lemma kConstant_inv_bound {R : ℝ} (hR : 1 ≤ R) (k : ℕ) :
    BesselMinusSmooth.kDerivativeConstant R⁻¹ k ≤ BesselMinusSmooth.kDerivativeConstant 1 k*R^(k+1) := by
  unfold BesselMinusSmooth.kDerivativeConstant
  simp only [div_inv_eq_mul,div_one,mul_pow,pow_succ]
  calc
    _ ≤ Real.exp 1*(k.factorial : ℝ)*(4^k*R^k)*((1+2*Real.pi)*R) := by
      gcongr
      nlinarith [Real.pi_pos]
    _ = _ := by ring

/-- Polynomial radial control for both signs on every positive half-line. -/
lemma kernel_deriv_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R t x : ℝ),
    1 ≤ R → R⁻¹ ≤ x → ∀ b : Bool,
      ‖iteratedDeriv k (kernel b t) x‖ ≤ C*R^(k+1)*(1+|t|)^(k+1) := by
  let J := BesselTransformSmooth.jDerivativeConstant 1 k
  let K := BesselMinusSmooth.kDerivativeConstant 1 k
  have hJ : 0 ≤ J := BesselTransformSmooth.jDerivativeConstant_nonneg (by norm_num) k
  have hK : 0 < K := BesselMinusSmooth.kDerivativeConstant_pos (by norm_num) k
  refine ⟨2^(k+1)*(J+K),by positivity,?_⟩
  intro R t x hR hx b
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have ha : 0 < R⁻¹ := inv_pos.mpr hR0
  have hkpos := BesselMinusSmooth.kDerivativeConstant_pos ha k
  have he : 2*I*(t : ℂ)=I*((2*t : ℝ) : ℂ) := by push_cast; ring
  cases b
  · change ‖iteratedDeriv k (fun x => BesselJ.J (2*I*(t : ℂ)) x/(Real.cosh (Real.pi*t) : ℂ)) x‖ ≤ _
    rw [iteratedDeriv_div_const,he]
    apply (BesselTransformSmooth.norm_iteratedDeriv_J_div_cosh_le t k ha hx).trans
    calc
      _ ≤ (2^(k+1)*(J*R^k))*(1+|t|)^k := by
        gcongr
        exact jConstant_inv_bound hR k
      _ ≤ (2^(k+1)*((J+K)*R^(k+1)))*(1+|t|)^(k+1) := by
        gcongr
        · linarith
        · omega
        · linarith [abs_nonneg t]
        · omega
      _ = _ := by ring
  · change ‖iteratedDeriv k (fun x => BesselK.K (2*I*(t : ℂ)) x*(Real.sinh (Real.pi*t) : ℂ)) x‖ ≤ _
    rw [iteratedDeriv_mul_const_field,he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (BesselMinusSmooth.kDerivativeConstant R⁻¹ k*(1+|2*t|)^(k+1)*Real.exp (-Real.pi*|2*t|/2))*Real.exp (Real.pi*|t|) :=
        mul_le_mul (BesselMinusSmooth.norm_iteratedDeriv_K_imaginary_abs_le (2*t) k ha hx)
          (by simpa only [abs_mul,abs_of_pos Real.pi_pos] using abs_sinh_le_exp (Real.pi*t))
          (abs_nonneg _) (by positivity)
      _ = BesselMinusSmooth.kDerivativeConstant R⁻¹ k*(1+2*|t|)^(k+1) := by
        rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2),mul_assoc,← Real.exp_add]
        rw [show -Real.pi*(2*|t|)/2+Real.pi*|t|=0 by ring,Real.exp_zero,mul_one]
      _ ≤ (K*R^(k+1))*(2*(1+|t|))^(k+1) := by
        gcongr
        · exact kConstant_inv_bound hR k
        · linarith
      _ ≤ ((J+K)*R^(k+1))*(2*(1+|t|))^(k+1) := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring

lemma contDiff_dilate (b : Bool) (t : ℝ) {X : ℝ} (hX : 0 < X) :
    ContDiffOn ℝ ∞ (fun z => kernel b t (X*z)) (Ioi 0) :=
  (kernel_smooth b t).comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ hz => mul_pos hX hz)

/-- Fixed-order dilated kernel bounds uniform in all spectral and argument parameters. -/
lemma dilated_deriv_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R X t z : ℝ),
    1 ≤ R → R⁻¹ ≤ X → X ≤ R → 1 ≤ z → ∀ b : Bool,
      ‖iteratedFDeriv ℝ k (fun z => kernel b t (X*z)) z‖ ≤ C*R^(2*k+1)*(1+|t|)^(k+1) := by
  obtain ⟨C,hC,hb⟩ := kernel_deriv_bound k
  refine ⟨C,hC,?_⟩
  intro R X t z hR hXl hXu hz b
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hX : 0 < X := (inv_pos.mpr hR0).trans_le hXl
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    RescaledMinusJets.iteratedDeriv_dilate (kernel_smooth b t) hX hz0,norm_smul,
    Real.norm_eq_abs,abs_of_pos (pow_pos hX k)]
  have hXz : R⁻¹ ≤ X*z := hXl.trans (le_mul_of_one_le_right hX.le hz)
  calc
    _ ≤ R^k*(C*R^(k+1)*(1+|t|)^(k+1)) := by
      gcongr
      exact hb R t (X*z) hR hXz b
    _ = _ := by rw [show 2*k+1=k+(k+1) by omega,pow_add]; ring

/-- One bound controls every radial order needed in a finite spatial jet. -/
lemma dilated_finite_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (R X t z : ℝ),
    1 ≤ R → R⁻¹ ≤ X → X ≤ R → 1 ≤ z → ∀ (b : Bool) (k : ℕ), k ≤ n →
      ‖iteratedFDeriv ℝ k (fun z => kernel b t (X*z)) z‖ ≤ C*R^(2*n+1)*(1+|t|)^(n+1) := by
  choose C hC hb using dilated_deriv_bound
  let D := ∑ k ∈ Finset.range (n+1), C k
  have hD : 0 < D := Finset.sum_pos (fun i _ => hC i) ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨D,hD,?_⟩
  intro R X t z hR hXl hXu hz b k hk
  apply (hb k R X t z hR hXl hXu hz b).trans
  have hc : C k ≤ D := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_range.mpr (by omega))
  gcongr <;> first | omega | linarith [abs_nonneg t]

end DirichletWeylBound.ShortUniformRadial
