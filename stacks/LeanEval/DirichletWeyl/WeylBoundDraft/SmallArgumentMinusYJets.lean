module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallArgumentMinus
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledMinusDerivative

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.SmallArgumentMinusYJets

open Complex MeasureTheory Set Filter SmallArgumentMinus
open scoped Topology

noncomputable def iJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ x t : ℝ) : ℂ :=
  ModifiedIContour.kernel (fun u : ℝ => SpectralTest.lowTest T (u : ℂ)) x t *
    GL2ComplexWeight.scaledJet χ 1 l (t : ℂ) y₁ * GL2ComplexWeight.scaledJet χ 2 m (t : ℂ) y₂

lemma rotatedJet_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x u : ℝ) :
    rotatedJet χ l m T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I) = iJet χ l m T y₁ y₂ x u := by
  have he : -I*((0 : ℂ)+(u : ℂ)*I) = (u : ℂ) := by ring_nf; simp
  simp only [SmallArgumentMinus.rotatedJet,he,ModifiedIContour.rotatedKernel_zero,iJet]

lemma integrable_iJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T y₁ y₂ x : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    Integrable (iJet χ l m T y₁ y₂ x) := by
  obtain ⟨g,hg,hb,_,_⟩ := exists_strip_majorant χ l m (δ := 1/4) (by norm_num) (by norm_num) hT hy₁ hy₂ hx
  have hc : Continuous (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x ((0 : ℂ)+(u : ℂ)*I)) := by
    apply (differentiableOn_rotatedJet χ l m (δ := 1/4) (by norm_num) hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  simpa only [rotatedJet_zero] using hg.mono' hc.aestronglyMeasurable (Eventually.of_forall (hb 0 (by norm_num)))

lemma integrand_connection {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T : ℝ)
    {y₁ y₂ x : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) (t : ℝ) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledMinusDerivative.jetIntegrand χ T 0 l m x y₁ y₂ t =
      ((Real.pi : ℂ)/(4*I)*(Real.exp |x| : ℂ)) *
        (-iJet χ l m T y₁ y₂ x (-t)-iJet χ l m T y₁ y₂ x t) := by
  have he : I*((2*(-t) : ℝ) : ℂ) = -(I*((2*t : ℝ) : ℂ)) := by push_cast; ring
  unfold CoupledMinusDerivative.jetIntegrand CoupledMinusDerivative.spectralJet BesselMinusSmooth.minusKernelJet
  simp only [iteratedDeriv_zero]
  rw [BesselIKConnection.imaginary_connection t hx,
    ← BesselIOrder.exp_mul_dampedI (-(I*(2*t : ℝ))) x,
    ← BesselIOrder.exp_mul_dampedI (I*(2*t : ℝ)) x]
  unfold iJet ModifiedIContour.kernel
  rw [he]
  simp only [Complex.ofReal_neg,GL2ComplexWeight.scaledJet_neg,mul_neg,Real.cosh_neg,SpectralTest.lowTest_even]
  rw [GL2ComplexWeight.scaledJet_real χ 1 (by norm_num) l t hy₁,
    GL2ComplexWeight.scaledJet_real χ 2 (by norm_num) m t hy₂]
  ring

/-- Exact normalization of every actual mixed-y K spectral derivative. -/
theorem normalized_jet_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {δ T y₁ y₂ x : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*CoupledMinusDerivative.jet χ T 0 l m x y₁ y₂ =
      ((Real.pi : ℂ)*I/2)*(Real.exp |x| : ℂ)*
        VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (1/2-δ) := by
  have hi := integrable_iJet χ l m hT hy₁ hy₂ hx
  rw [CoupledMinusDerivative.jet,← integral_const_mul]
  simp_rw [integrand_connection χ l m T hy₁ hy₂ hx]
  have hn : Integrable (fun t : ℝ => -iJet χ l m T y₁ y₂ x (-t)) := hi.comp_neg.neg
  rw [integral_const_mul,integral_sub hn hi,integral_neg,integral_neg_eq_self,
    ← verticalIntegral_zero_eq_shift χ l m hδ hδ' hT hy₁ hy₂ hx,VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,rotatedJet_zero]
  have hI : I⁻¹ = -I := by simp
  simp only [div_eq_mul_inv,mul_inv_rev,hI]
  ring

lemma exists_jet_exp_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      y₁^l*y₂^m*‖CoupledMinusDerivative.jet χ T 0 l m x y₁ y₂‖ ≤
        C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_rotatedJet_line_bound hδ hδ' l m
  refine ⟨Real.pi/2*C,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have he := congrArg norm (normalized_jet_eq_shift χ l m hδ hδ' hT hy₁ hy₂ hx)
  have hn : ‖(Real.pi : ℂ)*I/2‖ = Real.pi/2 := by simp [Complex.norm_real,Real.norm_eq_abs,Real.pi_nonneg]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁,abs_of_pos hy₂] at he
  rw [he]
  norm_num only [norm_div,norm_mul,norm_I,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_pos (Real.exp_pos _),mul_one]
  calc
    _ ≤ (Real.pi/2*Real.exp |x|)*(C*x^(1-2*δ)*T^(1+2*δ)) :=
      mul_le_mul_of_nonneg_left (hb χ T y₁ y₂ x hT hy₁ hy₂ hx).2 (by positivity)
    _ = _ := by ring

theorem exists_mixed_y_exp_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (l m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      y₁^l*y₂^m*‖iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => CoupledMinusDecay.transform χ T y₁ y₂ x) y₁) y₂‖ ≤
          C*Real.exp |x| *x^(1-2*δ)*T^(1+2*δ) := by
  obtain ⟨C,hC,hb⟩ := exists_jet_exp_bound hδ hδ' l m
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have he := CoupledMinusDerivative.iteratedDeriv_transform_mixed χ hT 0 l m hx hy₁ hy₂
  simp only [iteratedDeriv_zero] at he
  rw [he]
  exact hb χ T y₁ y₂ x hT hy₁ hy₂ hx

end DirichletWeylBound.SmallArgumentMinusYJets
