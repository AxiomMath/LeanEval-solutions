module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ScaledVariationTransfer
open MeasureTheory Filter

/-- Fixed mass of the real integrable decay kernel. -/
def kernelMass : ℝ := ∫ v : ℝ, ShortSmallTail.kernel v

lemma kernelMass_nonneg : 0≤kernelMass := integral_nonneg ShortSmallTail.kernel_nonneg

/-- Bochner integrability and an exact inverse-width gain for a vector-valued envelope. -/
theorem integrable_mass {E : Type*} [NormedAddCommGroup E] {f : ℝ→E}
    {M Δ : ℝ} (hΔ : 0<Δ) (hf : AEStronglyMeasurable f)
    (hb : ∀v,‖f v‖≤M*(1/(1+Δ*|v|)^2)) :
    Integrable f ∧ (∫v : ℝ,‖f v‖)≤M*kernelMass/Δ := by
  have hmajor := (ShortSmallTail.integrable_scaled_kernel hΔ).const_mul M
  have hi : Integrable f := hmajor.mono' hf (Eventually.of_forall hb)
  refine ⟨hi,(integral_mono hi.norm hmajor hb).trans_eq ?_⟩
  rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel hΔ]
  unfold kernelMass
  ring

/-- The derivative's Delta factor cancels the integral's inverse width for any normed target. -/
theorem derivative_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ→E} (hf : ContDiff ℝ 1 f) {M Δ : ℝ} (hΔ : 0<Δ)
    (hb : ∀v,‖deriv f v‖≤M*Δ*(1/(1+Δ*|v|)^2)) :
    Integrable (deriv f) ∧ (∫v : ℝ,‖deriv f v‖)≤M*kernelMass := by
  obtain ⟨hi,hm⟩ := integrable_mass hΔ (hf.continuous_deriv (by norm_num)).aestronglyMeasurable hb
  refine ⟨hi,hm.trans_eq ?_⟩
  field_simp

/-- Multiplication by a cutoff costs its supremum and true total variation.
No bound by derivative-supremum times interval length is used. -/
theorem cutoff_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : ℝ→E} {κ : ℝ→ℂ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) {M Δ B V : ℝ}
    (hΔ : 0<Δ) (hM : 0≤M) (hB : 0≤B)
    (hb : ∀v,‖f v‖≤M) (hκb : ∀v,‖κ v‖≤B)
    (hdf : ∀v,‖deriv f v‖≤M*Δ*(1/(1+Δ*|v|)^2))
    (hiκ : Integrable (deriv κ)) (hV : (∫v : ℝ,‖deriv κ v‖)≤V) :
    (∀v,‖κ v • f v‖≤B*M) ∧ Integrable (deriv (fun v=>κ v • f v)) ∧
      (∫v : ℝ,‖deriv (fun v=>κ v • f v) v‖)≤M*(B*kernelMass+V) := by
  obtain ⟨hi,hm⟩ := derivative_mass hf hΔ hdf
  have hd (v : ℝ) : deriv (fun v=>κ v • f v) v=κ v • deriv f v+deriv κ v • f v :=
    (((hκ.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
  have hmajor : Integrable (fun v=>B*‖deriv f v‖+M*‖deriv κ v‖) :=
    (hi.norm.const_mul B).add (hiκ.norm.const_mul M)
  have hpoint (v : ℝ) : ‖deriv (fun v=>κ v • f v) v‖≤B*‖deriv f v‖+M*‖deriv κ v‖ := by
    rw [hd]
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (hκb v) (norm_nonneg _))
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hb v) (norm_nonneg (deriv κ v)))
  have hprod : ContDiff ℝ 1 (fun v=>κ v • f v) := hκ.smul hf
  have hip : Integrable (deriv (fun v=>κ v • f v)) := hmajor.mono'
    (hprod.continuous_deriv (by norm_num)).aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨fun v=>?_,hip,?_⟩
  · rw [norm_smul]
    exact mul_le_mul (hκb v) (hb v) (norm_nonneg _) hB
  · calc
      _ ≤ ∫v : ℝ,B*‖deriv f v‖+M*‖deriv κ v‖ := integral_mono hip.norm hmajor hpoint
      _ = B*(∫v : ℝ,‖deriv f v‖)+M*(∫v : ℝ,‖deriv κ v‖) := by
        rw [integral_add (hi.norm.const_mul B) (hiκ.norm.const_mul M),integral_const_mul,integral_const_mul]
      _ ≤ B*(M*kernelMass)+M*V := add_le_add (mul_le_mul_of_nonneg_left hm hB)
        (mul_le_mul_of_nonneg_left hV hM)
      _ = _ := by ring

/-- Only the values on the cutoff support are needed. Outside that support,
both the cutoff and its derivative vanish. -/
theorem cutoff_variation_on_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f : ℝ→E} {κ : ℝ→ℂ}
    (hf : ContDiff ℝ 1 f) (hκ : ContDiff ℝ 1 κ) {M Δ B V : ℝ}
    (hΔ : 0<Δ) (hM : 0≤M) (hB : 0≤B)
    (hb : ∀v∈tsupport κ,‖f v‖≤M) (hκb : ∀v,‖κ v‖≤B)
    (hdf : ∀v∈tsupport κ,‖deriv f v‖≤M*Δ*(1/(1+Δ*|v|)^2))
    (hiκ : Integrable (deriv κ)) (hV : (∫v : ℝ,‖deriv κ v‖)≤V) :
    (∀v,‖κ v • f v‖≤B*M) ∧ Integrable (deriv (fun v=>κ v • f v)) ∧
      (∫v : ℝ,‖deriv (fun v=>κ v • f v) v‖)≤M*(B*kernelMass+V) := by
  have hd (v : ℝ) : deriv (fun v=>κ v • f v) v=κ v • deriv f v+deriv κ v • f v :=
    (((hκ.differentiable (by norm_num)).differentiableAt.hasDerivAt).smul
      ((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)).deriv
  have hk := (ShortSmallTail.integrable_scaled_kernel hΔ).const_mul (B*M*Δ)
  have hm := hiκ.norm.const_mul M
  have hmajor := hk.add hm
  have hpoint (v : ℝ) : ‖deriv (fun v=>κ v • f v) v‖≤
      B*M*Δ*(1/(1+Δ*|v|)^2)+M*‖deriv κ v‖ := by
    rw [hd]
    by_cases hv : v∈tsupport κ
    · apply (norm_add_le _ _).trans
      simp only [norm_smul]
      apply add_le_add
      · calc
          ‖κ v‖*‖deriv f v‖ ≤ B*(M*Δ*(1/(1+Δ*|v|)^2)) :=
            mul_le_mul (hκb v) (hdf v hv) (norm_nonneg _) hB
          _ = _ := by ring
      · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hb v hv) (norm_nonneg (deriv κ v))
    · rw [image_eq_zero_of_notMem_tsupport hv,deriv_of_notMem_tsupport hv]
      simp only [zero_smul,add_zero,norm_zero]
      positivity
  have hprod : ContDiff ℝ 1 (fun v=>κ v • f v) := hκ.smul hf
  have hip : Integrable (deriv (fun v=>κ v • f v)) := hmajor.mono'
    (hprod.continuous_deriv (by norm_num)).aestronglyMeasurable (Eventually.of_forall hpoint)
  refine ⟨fun v=>?_,hip,?_⟩
  · by_cases hv : v∈tsupport κ
    · rw [norm_smul]
      exact mul_le_mul (hκb v) (hb v hv) (norm_nonneg _) hB
    · rw [image_eq_zero_of_notMem_tsupport hv,zero_smul,norm_zero]
      exact mul_nonneg hB hM
  · calc
      _ ≤ ∫v : ℝ,B*M*Δ*(1/(1+Δ*|v|)^2)+M*‖deriv κ v‖ :=
        integral_mono hip.norm hmajor hpoint
      _ = B*M*kernelMass+M*(∫v : ℝ,‖deriv κ v‖) := by
        rw [integral_add hk hm,integral_const_mul,integral_const_mul,
          ShortSmallTail.integral_scaled_kernel hΔ]
        unfold kernelMass
        field_simp
      _ ≤ B*M*kernelMass+M*V := add_le_add le_rfl (mul_le_mul_of_nonneg_left hV hM)
      _ = _ := by ring

end DirichletWeylBound.ScaledVariationTransfer
