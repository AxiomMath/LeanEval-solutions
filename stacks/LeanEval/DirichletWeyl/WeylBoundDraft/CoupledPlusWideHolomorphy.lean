module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2WideWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInterior

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledPlusWideHolomorphy
open Complex Set CoupledPlusInterior

/-- The actual rotated regularized low kernel is holomorphic past the removable half-line point. -/
theorem differentiableOn_rotatedKernel {T x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (LowPlusBessel.rotatedKernel T x) {w : ℂ | w.re ∈ Icc 0 (3/4)} := by
  intro w hw
  have hj := (LowPlusBessel.differentiableAt_J_order (ν := 2*w) (by norm_num; linarith [hw.1]) hx).comp w
    (show DifferentiableAt ℂ (fun z : ℂ => 2*z) w by fun_prop)
  have hq := LowPlusBessel.differentiableAt_canceledRatio (w := w)
    (by rw [abs_of_nonneg hw.1]; linarith [hw.2])
  exact ((((hj.mul (by fun_prop)).mul (by fun_prop)).mul hq).div_const _).differentiableWithinAt

/-- Rotation stays strictly inside the ORIGINAL GL2 holomorphy strip. -/
theorem rotated_mem_closedStrip {w : ℂ} (hw : w.re ∈ Icc 0 (3/4)) :
    -I*w ∈ GL2WideWeight.closedStrip := by
  change |(-I*w).im| ≤ 3/4
  simp only [mul_im,I_re,neg_im,I_im,zero_mul,neg_mul,one_mul,zero_add,abs_neg]
  rw [abs_of_nonneg hw.1]
  exact hw.2

/-- Both actual GL2 factors retain holomorphy on the enlarged contour rectangle. -/
theorem differentiableOn_rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    DifferentiableOn ℂ (rotatedJet χ l m T y₁ y₂ x) {w : ℂ | w.re ∈ Icc 0 (3/4)} := by
  intro w hw
  have hz := GL2WideWeight.closedStrip_subset (rotated_mem_closedStrip hw)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w (by fun_prop)
  exact (((differentiableOn_rotatedKernel hx) w hw).mul h₁.differentiableWithinAt).mul h₂.differentiableWithinAt

/-- Uniform actual GL2 pair bound on every line of the enlarged strip. -/
theorem exists_weight_pair_bound (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c u y₁ y₂ : ℝ), c ∈ Icc 0 (3/4) →
      0 < y₁ → 0 < y₂ →
      ‖GL2ComplexWeight.scaledJet χ 1 l (-I*((c:ℂ)+(u:ℂ)*I)) y₁‖ *
        ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((c:ℂ)+(u:ℂ)*I)) y₂‖ ≤
        C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6 := by
  obtain ⟨C₁,hC₁,hb₁⟩ := GL2WideWeight.exists_scaledJet_bound 1 (by norm_num) l
  obtain ⟨C₂,hC₂,hb₂⟩ := GL2WideWeight.exists_scaledJet_bound 2 (by norm_num) m
  refine ⟨C₁*C₂,by positivity,?_⟩
  intro q χ c u y₁ y₂ hc hy₁ hy₂
  have hz := rotated_mem_closedStrip (w := (c:ℂ)+(u:ℂ)*I) (by simpa using hc)
  have hp := mul_le_mul (hb₁ χ _ hz y₁ hy₁) (hb₂ χ _ hz y₂ hy₂) (norm_nonneg _) (by positivity)
  have hre : (-I*((c:ℂ)+(u:ℂ)*I)).re = u := by simp
  simp only [hre] at hp
  refine le_of_eq_of_le ?_ (hp.trans_eq ?_)
  · norm_num
  · ring

end DirichletWeylBound.CoupledPlusWideHolomorphy
