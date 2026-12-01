module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshNormalFormJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralLocalized
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshWeightedMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.CoshSpectralCoefficientJets
open CoshNormalForm CoshLocalizedAmplitude CoshSpectralLocalized PlusCoshMixedJets

/-- Unnormalized parameter derivative coefficient, defined from the genuine real-axis spectral jet. -/
def rawCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ : ℝ) (j : ℕ) : ℂ :=
  iteratedDeriv (2*j) (localized (realJet χ 0 l m T y₁ y₂)) 0

lemma contDiff_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    ContDiff ℝ ∞ (realJet χ 0 l m T y₁ y₂) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [iteratedDeriv_realJet_v χ j l m hT hy₁ hy₂]
  exact (hasDerivAt_realJet_v χ j l m hT hy₁ hy₂ v).differentiableAt

lemma rawCoefficient_eq_sum {ι : Type} [Fintype ι] (j : ℕ) (a : ι → ℂ) (k : ι → ℕ)
    (hf : ∀g : ℝ → ℂ, ContDiff ℝ ∞ g →
      iteratedDeriv (2*j) (localized g) 0=∑i,a i*iteratedDeriv (k i) g 0)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    rawCoefficient χ l m T y₁ y₂ j=∑i,a i*realJet χ (k i) l m T y₁ y₂ 0 := by
  rw [rawCoefficient,hf _ (contDiff_realJet χ l m hT hy₁ hy₂)]
  simp_rw [iteratedDeriv_realJet_v χ _ l m hT hy₁ hy₂]

lemma coefficient_eq_sum {ι : Type} [Fintype ι] (j : ℕ) (a : ι → ℂ) (k : ι → ℕ)
    (hf : ∀g : ℝ → ℂ, ContDiff ℝ ∞ g →
      iteratedDeriv (2*j) (localized g) 0=∑i,a i*iteratedDeriv (k i) g 0)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    coefficient χ l m T y₁ y₂ j=∑i,a i*PlusCoshAmplitude.jet χ (k i) l m T y₁ y₂ 0 := by
  rw [coefficient,hf _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂),
    normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
  simp_rw [PlusCoshAmplitude.iteratedDeriv_jet_v χ _ l m hT hy₁ hy₂]

lemma coefficient_eq_scaled {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    coefficient χ l m T y₁ y₂ j=(y₁ : ℂ)^l*(y₂ : ℂ)^m*rawCoefficient χ l m T y₁ y₂ j := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  rw [coefficient_eq_sum j a k hf χ l m hT hy₁ hy₂,
    rawCoefficient_eq_sum j a k hf χ l m hT hy₁ hy₂,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← scaled_realJet χ (k i) l m T 0 hy₁ hy₂]
  ring

lemma hasDerivAt_rawCoefficient_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    HasDerivAt (fun y₁ => rawCoefficient χ l m T y₁ y₂ j)
      (rawCoefficient χ (l+1) m T y₁ y₂ j) y₁ := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  have he : (fun y₁ => rawCoefficient χ l m T y₁ y₂ j)=ᶠ[𝓝 y₁]
      fun y₁ => ∑i,a i*realJet χ (k i) l m T y₁ y₂ 0 := by
    filter_upwards [Ioi_mem_nhds hy₁] with z hz
    exact rawCoefficient_eq_sum j a k hf χ l m hT hz hy₂
  rw [rawCoefficient_eq_sum j a k hf χ (l+1) m hT hy₁ hy₂]
  exact (HasDerivAt.fun_sum (fun i _ =>
    (hasDerivAt_realJet_y1 χ (k i) l m hT hy₁ hy₂ 0).const_mul (a i))).congr_of_eventuallyEq he

lemma hasDerivAt_rawCoefficient_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    HasDerivAt (fun y₂ => rawCoefficient χ l m T y₁ y₂ j)
      (rawCoefficient χ l (m+1) T y₁ y₂ j) y₂ := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  have he : (fun y₂ => rawCoefficient χ l m T y₁ y₂ j)=ᶠ[𝓝 y₂]
      fun y₂ => ∑i,a i*realJet χ (k i) l m T y₁ y₂ 0 := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact rawCoefficient_eq_sum j a k hf χ l m hT hy₁ hz
  rw [rawCoefficient_eq_sum j a k hf χ l (m+1) hT hy₁ hy₂]
  exact (HasDerivAt.fun_sum (fun i _ =>
    (hasDerivAt_realJet_y2 χ (k i) l m hT hy₁ hy₂ 0).const_mul (a i))).congr_of_eventuallyEq he

lemma iteratedDeriv_rawCoefficient_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv l (fun y₁ => rawCoefficient χ 0 m T y₁ y₂ j) y₁=rawCoefficient χ l m T y₁ y₂ j :=
  CoupledPlusInterior.iteratedDeriv_sequence (fun l y₁ => rawCoefficient χ l m T y₁ y₂ j)
    (fun l _ hy₁ => hasDerivAt_rawCoefficient_y1 χ l m j hT hy₁ hy₂) l hy₁

lemma iteratedDeriv_rawCoefficient_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l
      (fun y₁ => rawCoefficient χ 0 0 T y₁ y₂ j) y₁) y₂=rawCoefficient χ l m T y₁ y₂ j := by
  have he : (fun y₂ => iteratedDeriv l (fun y₁ => rawCoefficient χ 0 0 T y₁ y₂ j) y₁)=ᶠ[𝓝 y₂]
      fun y₂ => rawCoefficient χ l 0 T y₁ y₂ j := by
    filter_upwards [Ioi_mem_nhds hy₂] with z hz
    exact iteratedDeriv_rawCoefficient_y1 χ l 0 j hT hy₁ hz
  rw [he.iteratedDeriv_eq]
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun m y₂ => rawCoefficient χ l m T y₁ y₂ j)
    (fun m _ hy₂ => hasDerivAt_rawCoefficient_y2 χ l m j hT hy₁ hy₂) m hy₂

/-- The finite spectral coefficients have actual mixed parameter derivatives. -/
theorem normalized_coefficient_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (l m j : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => coefficient χ 0 0 T y₁ y₂ j) y₁) y₂=
      coefficient χ l m T y₁ y₂ j := by
  have he (u v : ℝ) (hu : 0<u) (hv : 0<v) :
      coefficient χ 0 0 T u v j=rawCoefficient χ 0 0 T u v j := by
    simpa using coefficient_eq_scaled χ 0 0 j hT hu hv
  rw [CoshWeightedMixedJets.iteratedDeriv_mixed_congr he l m hy₁ hy₂,
    iteratedDeriv_rawCoefficient_mixed χ l m j hT hy₁ hy₂,
    coefficient_eq_scaled χ l m j hT hy₁ hy₂]

/-- Every coefficient retains the explicit derivative-order power T^(2j). -/
theorem exists_coefficient_bound (j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ : ℝ),
      1≤T → 0<y₁ → 0<y₂ → ‖coefficient χ l m T y₁ y₂ j‖≤C*T^(2*j) := by
  obtain ⟨ι,hι,a,k,hk,hf⟩ := CoshNormalFormJets.exists_zero_formula (2*j)
  choose c hc hb using (fun i => PlusCoshAmplitude.exists_jet_schwartz 0 (k i) l m)
  let C : ℝ := ∑i,‖a i‖*c i
  have hC : 0≤C := Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hc i).le)
  refine ⟨C+1,by positivity,?_⟩
  intro q χ T y₁ y₂ hT hy₁ hy₂
  rw [coefficient_eq_sum j a k hf χ l m hT hy₁ hy₂]
  calc
    _ ≤ ∑i,‖a i*PlusCoshAmplitude.jet χ (k i) l m T y₁ y₂ 0‖ := norm_sum_le _ _
    _ ≤ ∑i,‖a i‖*(c i*T^(2*j)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hh : ‖PlusCoshAmplitude.jet χ (k i) l m T y₁ y₂ 0‖≤c i*T^(k i) := by
        simpa only [pow_zero,div_one] using hb i χ T y₁ y₂ 0 hT hy₁ hy₂
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT (hk i)) (hc i).le)
    _ = C*T^(2*j) := by simp only [C,Finset.sum_mul,mul_assoc]
    _ ≤ _ := by gcongr;linarith

end DirichletWeylBound.CoshSpectralCoefficientJets
