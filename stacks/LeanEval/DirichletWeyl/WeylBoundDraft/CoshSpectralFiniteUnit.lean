module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralSpatialCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpectralFiniteUnit
open CoupledPoissonWeight RescaledMinusJets CoshSpectralSpatialCoefficients

/-- Every finite spectral correction is retained, with its inverse oscillation scale separated. -/
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) (u : Space) : ℂ :=
  ∑j∈Finset.range R, CoshSpectralOperator.coefficient s X j*correction χ j T Y₁ Y₂ u

lemma coefficient_scale (s X b : ℝ) (j : ℕ) :
    CoshSpectralOperator.coefficient s (X*b) j=
      CoshSpectralOperator.coefficient s X j*((b : ℂ)⁻¹)^j := by
  simp only [CoshSpectralOperator.coefficient,Complex.ofReal_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma unit_eq_profile {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ)
    (T Y₁ Y₂ s X : ℝ) (u : Space) :
    unit χ R T Y₁ Y₂ s X u=CoshSpatialUnit.multiplier u*
      CoshSpectralLocalized.profile χ R 0 0 T (Y₁*first u) (Y₂*second u) s (X*bessel u) := by
  unfold unit CoshSpectralLocalized.profile
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coefficient_scale,correction,CoshSpectralSpatialCoefficients.unit]
  ring

lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (s X : ℝ) :
    ContDiff ℝ ∞ (unit χ R T Y₁ Y₂ s X) :=
  ContDiff.sum (fun j _ => contDiff_const.mul (contDiff_correction χ j hT hY₁ hY₂))

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) :
    Function.support (unit χ R T Y₁ Y₂ s X) ⊆ Function.support DyadicRescale.profile := by
  intro u hu hz
  exact hu (by rw [unit_eq_profile];simp [CoshSpatialUnit.multiplier,hz])

lemma compact_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (R : ℕ) (T Y₁ Y₂ s X : ℝ) :
    HasCompactSupport (unit χ R T Y₁ Y₂ s X) :=
  HasCompactSupport.of_support_subset_isCompact DyadicRescale.compact_profile
    ((support_unit χ R T Y₁ Y₂ s X).trans subset_closure)

lemma unit_one {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ) (u : Space) :
    unit χ 1 T Y₁ Y₂ s X u=CoshSpatialUnit.unit χ T Y₁ Y₂ u := by
  simp [unit,CoshSpectralOperator.coefficient,correction,CoshSpectralSpatialCoefficients.unit_zero]

lemma coefficient_norm_bound {s X : ℝ} (hs : |s|≤1) (hX : 0<X) (j : ℕ) :
    ‖CoshSpectralOperator.coefficient s X j‖≤1/X^j := by
  have hf : (1 : ℝ)≤j.factorial := by exact_mod_cast Nat.succ_le_iff.mpr (Nat.factorial_pos j)
  simp only [CoshSpectralOperator.coefficient,norm_div,norm_pow,norm_mul,norm_I,mul_one,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX,Complex.norm_natCast]
  calc
    _ ≤ ((1 : ℝ)/X)^j/1 := by gcongr;linarith
    _ = _ := by rw [div_one,div_pow,one_pow]

/-- The sharp spectral T power is absorbed without changing the global height exponent. -/
lemma absorb {s T X : ℝ} (hs : |s|≤1) (hT : 1≤T) (hX : T^2≤X) (j : ℕ) :
    ‖CoshSpectralOperator.coefficient s X j‖*T^(2*j)≤1 := by
  have hX0 : 0<X := lt_of_lt_of_le (sq_pos_of_pos (by linarith)) hX
  calc
    _ ≤ (1/X^j)*T^(2*j) := mul_le_mul_of_nonneg_right (coefficient_norm_bound hs hX0 j) (by positivity)
    _ = (T^2/X)^j := by rw [div_pow,pow_mul];ring
    _ ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hX0).mpr hX)

/-- Uniform full spatial jets of the entire finite spectral expansion. -/
theorem exists_unit_bound (R N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ s X : ℝ),
      1≤T → 0<Y₁ → 0<Y₂ → |s|≤1 → T^2≤X →
      ∀ n≤N, ∀ u : Space, ‖iteratedFDeriv ℝ n (unit χ R T Y₁ Y₂ s X) u‖≤C := by
  choose C hC hCb using (fun j => exists_correction_bound j N)
  refine ⟨(∑j∈Finset.range R,C j)+1,by
    have : 0≤∑j∈Finset.range R,C j := Finset.sum_nonneg (fun j _ => (hC j).le)
    positivity,?_⟩
  intro q χ T Y₁ Y₂ s X hT hY₁ hY₂ hs hX n hn u
  unfold unit
  rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
    (contDiff_const.mul (contDiff_correction χ j hT hY₁ hY₂)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑j∈Finset.range R,C j := by
      apply Finset.sum_le_sum
      intro j _
      change ‖iteratedFDeriv ℝ n (fun u => CoshSpectralOperator.coefficient s X j • correction χ j T Y₁ Y₂ u) u‖≤_
      rw [iteratedFDeriv_const_smul_apply' ((contDiff_correction χ j hT hY₁ hY₂).of_le (by simp)).contDiffAt,norm_smul]
      calc
        _ ≤ ‖CoshSpectralOperator.coefficient s X j‖*(C j*T^(2*j)) :=
          mul_le_mul_of_nonneg_left (hCb j χ T Y₁ Y₂ hT hY₁ hY₂ n hn u) (norm_nonneg _)
        _ = C j*(‖CoshSpectralOperator.coefficient s X j‖*T^(2*j)) := by ring
        _ ≤ C j*1 := mul_le_mul_of_nonneg_left (absorb hs hT hX j) (hC j).le
        _ = _ := mul_one _
    _ ≤ _ := by linarith

end DirichletWeylBound.CoshSpectralFiniteUnit
