module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidVerticalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierJointFMass
open ProductMellin

def tailMass : ℝ := ∫y : ℝ,ShortSmallTail.kernel y

lemma tailMass_nonneg : 0≤tailMass := integral_nonneg ShortSmallTail.kernel_nonneg

/-- A genuine scalar-frequency tail of width V has integrable mass proportional to V. -/
lemma tail_integrable {V : ℝ} (hV : 0<V) :
    Integrable (fun y : ℝ => 1/(1+|y|/V)^4) ∧
      (∫y : ℝ,1/(1+|y|/V)^4)≤V*tailMass := by
  have hi := ShortSmallTail.integrable_scaled_kernel (inv_pos.mpr hV)
  have hb (y : ℝ) : 1/(1+|y|/V)^4≤1/(1+V⁻¹*|y|)^2 := by
    rw [show V⁻¹*|y|=|y|/V by ring]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity : 0≤|y|/V)) (by norm_num : 2≤4)
  have hc : Continuous (fun y : ℝ => 1/(1+|y|/V)^4) :=
    continuous_const.div ((continuous_const.add (continuous_abs.div_const V)).pow 4) (fun y => by positivity)
  have hg : Integrable (fun y : ℝ => 1/(1+|y|/V)^4) :=
    hi.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (by positivity)];exact hb y))
  refine ⟨hg,(integral_mono hg hi hb).trans_eq ?_⟩
  rw [ShortSmallTail.integral_scaled_kernel (inv_pos.mpr hV)]
  unfold tailMass
  rw [div_inv_eq_mul]
  ring

/-- Actual degree-four joint integrability and mass from a transverse radial estimate.
The all-y integral retains its full scalar-frequency width V. -/
theorem exists_bound (ρ : Fin 4 → ℝ) : ∃C : ℝ,0<C ∧
    ∀F : Space 4×ℝ → ℂ,Continuous F → ∀A V : ℝ,0≤A → 0<V →
    (∀t y,(1+‖t‖)^9*‖F (t,y)‖≤A/(1+|y|/V)^4) →
    Integrable (fun p : Space 4×ℝ => (1+‖verticalLine ρ p.1‖)^4*‖F p‖) ∧
    (∫p : Space 4×ℝ,(1+‖verticalLine ρ p.1‖)^4*‖F p‖)≤C*A*V := by
  obtain ⟨Cm,hCm,hm⟩ := RapidVerticalMass.exists_bound ρ
  have hK := tailMass_nonneg
  refine ⟨Cm*(tailMass+1),by positivity,?_⟩
  intro F hF A V hA hV hb
  let W : Space 4×ℝ → ℝ := fun p => (1+‖verticalLine ρ p.1‖)^4*‖F p‖
  have hcline : Continuous (verticalLine ρ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hW : Continuous W := (((continuous_const.add (hcline.comp continuous_fst).norm).pow 4).mul hF.norm)
  have hnon (p : Space 4×ℝ) : 0≤W p := by dsimp [W];positivity
  have hrow (y : ℝ) : Integrable (fun t : Space 4 => W (t,y)) ∧
      (∫t : Space 4,W (t,y))≤Cm*A/(1+|y|/V)^4 := by
    obtain ⟨hi,hh⟩ := hm (fun t => F (t,y)) (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (A/(1+|y|/V)^4) (by positivity) (fun t => hb t y)
    exact ⟨hi,hh.trans_eq (by ring)⟩
  obtain ⟨ht,htb⟩ := tail_integrable hV
  have he (y : ℝ) : (∫t : Space 4,‖W (t,y)‖)=(∫t : Space 4,W (t,y)) := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact Real.norm_of_nonneg (hnon (t,y))
  have hmi : AEStronglyMeasurable (fun y : ℝ => ∫t : Space 4,‖W (t,y)‖) :=
    hW.aestronglyMeasurable.norm.prod_swap.integral_prod_right'
  have hmI : Integrable (fun y : ℝ => ∫t : Space 4,‖W (t,y)‖) :=
    (ht.const_mul (Cm*A)).mono' hmi (Filter.Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),he]
      simpa only [mul_one_div] using (hrow y).2))
  have hi : Integrable W := (integrable_prod_iff' hW.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall (fun y => (hrow y).1),hmI⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫y : ℝ,∫t : Space 4,W (t,y) := integral_prod_symm _ hi
    _ ≤ ∫y : ℝ,(Cm*A)*(1/(1+|y|/V)^4) := integral_mono hi.integral_prod_right
      (ht.const_mul _) (fun y => by simpa only [mul_one_div] using (hrow y).2)
    _ = (Cm*A)*(∫y : ℝ,1/(1+|y|/V)^4) := integral_const_mul _ _
    _ ≤ (Cm*A)*(V*tailMass) := mul_le_mul_of_nonneg_left htb (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hA hV.le]

end DirichletWeylBound.CarrierJointFMass
