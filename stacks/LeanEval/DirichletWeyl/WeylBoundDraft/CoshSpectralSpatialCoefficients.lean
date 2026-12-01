module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralSpatialMoments
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralCoefficientJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpectralSpatialCoefficients
open CoupledPoissonWeight RescaledMinusJets CoshSpectralSpatialMoments

/-- Actual finite spectral coefficient, with the original fixed spatial multiplier. -/
def unit {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) (u : Space) : ℂ :=
  CoshSpatialUnit.multiplier u*CoshSpectralLocalized.coefficient χ 0 0 T (Y₁*first u) (Y₂*second u) j

lemma unit_eq_sum {ι : Type} [Fintype ι] (j : ℕ) (a : ι → ℂ) (k : ι → ℕ)
    (hf : ∀g : ℝ → ℂ, ContDiff ℝ ∞ g →
      iteratedDeriv (2*j) (CoshNormalForm.localized g) 0=∑i,a i*iteratedDeriv (k i) g 0)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) (u : Space) :
    unit χ j T Y₁ Y₂ u=∑i,a i*moment χ (k i) T Y₁ Y₂ u := by
  have hy₁ := mul_pos hY₁ (first_pos u)
  have hy₂ := mul_pos hY₂ (second_pos u)
  rw [unit,CoshSpectralCoefficientJets.coefficient_eq_scaled χ 0 0 j hT hy₁ hy₂]
  simp only [pow_zero,one_mul]
  rw [CoshSpectralCoefficientJets.rawCoefficient_eq_sum j a k hf χ 0 0 hT hy₁ hy₂,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [moment_eq_realJet]
  ring

/-- Joint smoothness of every actual spectral coefficient via its finite moment formula. -/
lemma contDiff_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (unit χ j T Y₁ Y₂) := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  rw [show unit χ j T Y₁ Y₂=fun u => ∑i,a i*moment χ (k i) T Y₁ Y₂ u from
    funext (unit_eq_sum j a k hf χ hT hY₁ hY₂)]
  exact ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_moment χ (k i) hT hY₁ hY₂))

lemma support_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) :
    Function.support (unit χ j T Y₁ Y₂) ⊆ Function.support DyadicRescale.profile := by
  intro u hu hz
  exact hu (by simp [unit,CoshSpatialUnit.multiplier,hz])

lemma compact_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) :
    HasCompactSupport (unit χ j T Y₁ Y₂) :=
  HasCompactSupport.of_support_subset_isCompact DyadicRescale.compact_profile
    ((support_unit χ j T Y₁ Y₂).trans subset_closure)

/-- The coefficient index costs exactly T^(2j), independently of spatial derivative order. -/
theorem exists_unit_bound (j N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ n≤N, ∀ u : Space, ‖iteratedFDeriv ℝ n (unit χ j T Y₁ Y₂) u‖≤C*T^(2*j) := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  choose C hC hCb using (fun i => exists_moment_bound (k i) N)
  let B : ℝ := ∑i,‖a i‖*C i
  have hB : 0≤B := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hC i).le)
  refine ⟨B+1,by positivity,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂ n hn u
  have hm (i : ι) := contDiff_moment χ (k i) hT hY₁ hY₂
  rw [show unit χ j T Y₁ Y₂=fun u => ∑i,a i*moment χ (k i) T Y₁ Y₂ u from
    funext (unit_eq_sum j a k hf χ hT hY₁ hY₂),
    iteratedFDeriv_fun_sum_apply (fun i _ => (contDiff_const.mul (hm i)).contDiffAt.of_le (by simp))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑i,‖a i‖*(C i*T^(2*j)) := by
      apply Finset.sum_le_sum
      intro i _
      change ‖iteratedFDeriv ℝ n (fun u => a i • moment χ (k i) T Y₁ Y₂ u) u‖≤_
      rw [iteratedFDeriv_const_smul_apply' ((hm i).of_le (by simp)).contDiffAt,norm_smul]
      exact mul_le_mul_of_nonneg_left ((hCb i χ T Y₁ Y₂ hT hY₁ hY₂ n hn u).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (hk i)) (hC i).le)) (norm_nonneg _)
    _ = B*T^(2*j) := by simp only [B,Finset.sum_mul,mul_assoc]
    _ ≤ _ := by gcongr;linarith

/-- The j=0 coefficient agrees with the original unit amplitude. -/
lemma unit_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ) (u : Space) :
    unit χ 0 T Y₁ Y₂ u=CoshSpatialUnit.unit χ T Y₁ Y₂ u := by
  rw [unit,CoshSpectralLocalized.coefficient_zero,CoshLocalizedAmplitude.normalizedAmplitude_zero,
    CoshSpatialUnit.unit_eq_amplitude]

/-- Fixed positive Bessel inverse powers retain every spectral correction. -/
def correction {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) (u : Space) : ℂ :=
  ((bessel u : ℂ)⁻¹)^j*unit χ j T Y₁ Y₂ u

lemma contDiff_inverse (j : ℕ) : ContDiff ℝ ∞ (fun u : Space => ((bessel u : ℂ)⁻¹)^j) :=
  ((Complex.ofRealCLM.contDiff.comp contDiff_bessel).inv
    (fun u => Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (bessel_lower u)).ne')).pow j

lemma contDiff_correction {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) {T Y₁ Y₂ : ℝ}
    (hT : 1≤T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) : ContDiff ℝ ∞ (correction χ j T Y₁ Y₂) :=
  (contDiff_inverse j).mul (contDiff_unit χ j hT hY₁ hY₂)

lemma support_correction {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ) (T Y₁ Y₂ : ℝ) :
    Function.support (correction χ j T Y₁ Y₂) ⊆ Function.support DyadicRescale.profile := by
  intro u hu
  exact support_unit χ j T Y₁ Y₂ (right_ne_zero_of_mul hu)

lemma exists_correction_bound (j N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ : ℝ), 1≤T → 0<Y₁ → 0<Y₂ →
      ∀ n≤N, ∀ u : Space, ‖iteratedFDeriv ℝ n (correction χ j T Y₁ Y₂) u‖≤C*T^(2*j) := by
  obtain ⟨D,hD,hDb⟩ := CompactJetBounds.exists_jet_bound (contDiff_inverse j) DyadicRescale.compact_profile N
  obtain ⟨C,hC,hCb⟩ := exists_unit_bound j N
  refine ⟨2^N*D*C,by positivity,?_⟩
  intro q χ T Y₁ Y₂ hT hY₁ hY₂
  apply CompactJetBounds.jet_bound_global isClosed_closure
    ((support_correction χ j T Y₁ Y₂).trans subset_closure) (by positivity) N
  intro n hn u hu
  have h := mul_jet_bound (contDiff_inverse j) (contDiff_unit χ j hT hY₁ hY₂) n u
    (by linarith) hC.le (p := 1) (e := T^(2*j)) le_rfl (by positivity)
    (fun i hi => hDb i (hi.trans hn) u hu)
    (fun i hi => by simpa using hCb χ T Y₁ Y₂ hT hY₁ hY₂ i (hi.trans hn) u)
  simp only [one_pow,mul_one] at h
  exact h.trans (by gcongr;norm_num)

end DirichletWeylBound.CoshSpectralSpatialCoefficients
