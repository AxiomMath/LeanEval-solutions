module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModifiedIWideContour
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusWideHolomorphy
public import LeanEval.DirichletWeyl.WeylBoundDraft.SmallArgumentMinus
public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CoupledMinusWideContour
open Complex MeasureTheory Set Filter SmallArgumentMinus WideBesselScalar
open scoped Topology

lemma differentiableOn_rotatedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) :
    DifferentiableOn ℂ (rotatedJet χ l m T y₁ y₂ x) {w : ℂ | w.re∈Icc (0:ℝ) (3/4)} := by
  intro w hw
  have hz := GL2WideWeight.closedStrip_subset (CoupledPlusWideHolomorphy.rotated_mem_closedStrip hw)
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 1 (by norm_num) l hz hy₁).comp w (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂) w :=
    (GL2ComplexWeight.differentiableAt_scaledJet χ 2 (by norm_num) m hz hy₂).comp w (by fun_prop)
  exact (((ModifiedIWideContour.differentiableOn_rotatedKernel hx) w hw).mul h₁.differentiableWithinAt).mul h₂.differentiableWithinAt

lemma exists_strip_exponential_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hx1 : x≤1) :
    ∃A : ℝ, 0<A ∧ ∀c∈Icc (0:ℝ) (3/4), ∀u : ℝ,
      ‖rotatedJet χ l m T y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖≤
        A*(1+|u|)^7*Real.exp (48*|u|-(u/T)^2) := by
  obtain ⟨A,hA,hkernel⟩ := ModifiedIWideContour.exists_strip_exponential_bound hT hx hx1
  obtain ⟨C,hC,hpair⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound l m
  refine ⟨A*C*y₁^(-2:ℝ)*y₂^(-2:ℝ),by positivity,?_⟩
  intro c hc u
  have hp := hpair χ c u y₁ y₂ hc hy₁ hy₂
  have hk := hkernel c hc u
  rw [rotatedJet,norm_mul,norm_mul]
  calc
    _ = ‖ModifiedIContour.rotatedKernel T x ((c:ℂ)+(u:ℂ)*I)‖*
        (‖GL2ComplexWeight.scaledJet χ 1 l (-I*((c:ℂ)+(u:ℂ)*I)) y₁‖*
          ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((c:ℂ)+(u:ℂ)*I)) y₂‖) := by ring
    _ ≤ (A*(1+|u|)*Real.exp (48*|u|-(u/T)^2))*(C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6) :=
      mul_le_mul hk hp (by positivity) (by positivity)
    _ = _ := by ring

lemma exists_strip_majorant {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hx1 : x≤1) :
    ∃g : ℝ→ℝ, Integrable g ∧
      (∀c∈Icc (0:ℝ) (3/4), ∀u : ℝ, ‖rotatedJet χ l m T y₁ y₂ x ((c:ℂ)+(u:ℂ)*I)‖≤g u) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) := by
  obtain ⟨A,hA,hb⟩ := exists_strip_exponential_bound χ l m hT hy₁ hy₂ hx hx1
  have hT0 : 0<T := by linarith
  let g : ℝ→ℝ := fun u => (A*Real.exp ((55*T)^2))*Real.exp (-(1/(2*T^2))*u^2)
  have hg : Integrable g := (integrable_exp_neg_mul_sq (by positivity : 0<1/(2*T^2))).const_mul _
  have hl : Tendsto g (cocompact ℝ) (𝓝 0) := by
    have h := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (by positivity : 0<1/(2*T^2)) 0
    simp only [Real.rpow_zero,one_mul] at h
    simpa only [mul_zero] using h.const_mul (A*Real.exp ((55*T)^2))
  refine ⟨g,hg,?_,hl.mono_left atTop_le_cocompact,hl.mono_left atBot_le_cocompact⟩
  intro c hc u
  calc
    _ ≤ A*((1+|u|)^7*Real.exp (48*|u|-(u/T)^2)) := by simpa only [mul_assoc] using hb c hc u
    _ ≤ A*(Real.exp ((55*T)^2)*Real.exp (-(1/(2*T^2))*u^2)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      simpa only [Nat.cast_ofNat,show (48+7:ℝ)=55 by norm_num] using height_pow_exp_gaussian_le hT0 7 u
    _ = g u := by dsimp [g];ring

lemma verticalIntegral_zero_eq_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hx1 : x≤1) :
    VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) 0 =
      VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (3/4) := by
  obtain ⟨g,hg,hb,ht,hbot⟩ := exists_strip_majorant χ l m hT hy₁ hy₂ hx hx1
  apply VerticalContour.vertical_integral_eq_of_majorant _ _ _ _ g hg _ ht hbot
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤3/4)] using differentiableOn_rotatedJet χ l m hy₁ hy₂ hx
  · simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤3/4)] using hb

/-- Exact original K transform on the shifted line; the canceled pole contributes no residue. -/
theorem transform_eq_shifted_line {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T y₁ y₂ x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hx : 0<x) (hx1 : x≤1) :
    CoupledMinusDecay.transform χ T y₁ y₂ x = ((Real.pi:ℂ)*I/2)*(Real.exp |x|:ℂ)*
      VerticalContour.verticalIntegral (rotatedJet χ 0 0 T y₁ y₂ x) (3/4) := by
  rw [SmallArgumentMinus.transform_eq_iIntegral χ hT hy₁ hy₂ hx,
    ← verticalIntegral_zero_eq_shift χ 0 0 hT hy₁ hy₂ hx hx1,VerticalContour.verticalIntegral]
  simp_rw [Complex.ofReal_zero,SmallArgumentMinus.rotatedJet_zero]

lemma exists_rotatedJet_line_bound (l m : ℕ) : ∃C : ℝ, 0<C ∧
    ∀{q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x →
      Integrable (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)) ∧
      ‖VerticalContour.verticalIntegral (rotatedJet χ l m T y₁ y₂ x) (3/4)‖≤
        C*x^(3/2:ℝ)*T^7*y₁^(-2:ℝ)*y₂^(-2:ℝ) := by
  obtain ⟨K,hK,hkernel⟩ := ModifiedIWideContour.exists_rotatedKernel_line_bound
  obtain ⟨C,hC,hpair⟩ := CoupledPlusWideHolomorphy.exists_weight_pair_bound l m
  obtain ⟨M,hM,hm⟩ := PlusCoshAmplitude.exists_gaussianHeight_moment 8
  refine ⟨K*C*M,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  have hT0 : 0<T := by linarith
  obtain ⟨hi,hm⟩ := hm T hT
  have hb (u : ℝ) : ‖rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)‖≤
      (K*C*x^(3/2:ℝ)*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)*PlusCoshAmplitude.gaussianHeight T 8 u := by
    have hp := hpair χ (3/4) u y₁ y₂ (by constructor <;> norm_num) hy₁ hy₂
    norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat] at hp
    have hk := hkernel T x hT hx u
    rw [rotatedJet,norm_mul,norm_mul]
    calc
      _ = ‖ModifiedIContour.rotatedKernel T x ((3/4:ℂ)+(u:ℂ)*I)‖*
          (‖GL2ComplexWeight.scaledJet χ 1 l (-I*((3/4:ℂ)+(u:ℂ)*I)) y₁‖*
            ‖GL2ComplexWeight.scaledJet χ 2 m (-I*((3/4:ℂ)+(u:ℂ)*I)) y₂‖) := by ring
      _ ≤ ((K*x^(3/2:ℝ)/T^2)*(Real.exp (-(u/T)^2)*(1+|u|)^2))*
          (C*y₁^(-2:ℝ)*y₂^(-2:ℝ)*(1+|u|)^6) := mul_le_mul hk hp (by positivity) (by positivity)
      _ = _ := by unfold PlusCoshAmplitude.gaussianHeight;ring
  have hc : Continuous (fun u : ℝ => rotatedJet χ l m T y₁ y₂ x ((3/4:ℂ)+(u:ℂ)*I)) := by
    apply (differentiableOn_rotatedJet χ l m hy₁ hy₂ hx).continuousOn.comp_continuous (by fun_prop)
    intro u
    norm_num
  have hint := (hi.const_mul (K*C*x^(3/2:ℝ)*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)).mono'
    hc.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hint,?_⟩
  rw [VerticalContour.verticalIntegral]
  norm_num only [Complex.ofReal_div,Complex.ofReal_ofNat]
  calc
    _ ≤ ∫u : ℝ, (K*C*x^(3/2:ℝ)*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)*PlusCoshAmplitude.gaussianHeight T 8 u :=
      norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall hb)
    _ = (K*C*x^(3/2:ℝ)*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)*(∫u : ℝ, PlusCoshAmplitude.gaussianHeight T 8 u) := integral_const_mul _ _
    _ ≤ (K*C*x^(3/2:ℝ)*y₁^(-2:ℝ)*y₂^(-2:ℝ)/T^2)*(M*T^(8+1)) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp

end DirichletWeylBound.CoupledMinusWideContour
