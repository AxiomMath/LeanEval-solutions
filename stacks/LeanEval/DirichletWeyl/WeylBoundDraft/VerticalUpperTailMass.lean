module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateRadialEnvelope
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.VerticalUpperTailMass
open ProductMellin

/-- Split genuine scalar decay between an arbitrary U saving and an integrable
scalar majorant, retaining polynomial shear growth. -/
theorem scalar_bound (n A : ℕ) {U c : ℝ} (hU : 0<U) (hc : 1≤c) (y : ℝ) :
    (1+|y|)^n*(1+c*U+|y|)^(-((n+A+2:ℕ):ℝ)) ≤ (1/U^A)/(1+|y|)^2 := by
  have hcp : 0≤c*U := mul_nonneg (by linarith) hU.le
  have hbase : 0<1+c*U+|y| := by positivity
  rw [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,←div_eq_mul_inv,div_div]
  apply (div_le_div_iff₀ (pow_pos hbase _) (by positivity : 0<U^A*(1+|y|)^2)).mpr
  calc
    _ = U^A*(1+|y|)^(n+2) := by rw [pow_add];ring
    _ ≤ (1+c*U+|y|)^A*(1+c*U+|y|)^(n+2) := by
      gcongr
      · nlinarith [abs_nonneg y,mul_le_mul_of_nonneg_right hc hU.le]
      · linarith
    _ = _ := by simp only [pow_add];ring

/-- An actual upper-spectral tail has arbitrary inverse-U joint mass, including
all polynomial shear weights. The scalar region may be any measurable set. -/
theorem exists_bound (ρ : Fin 4 → ℝ) (n A : ℕ) : ∃C : ℝ,0<C ∧
    ∀F : Space 4×ℝ → ℂ,Continuous F → ∀B U c : ℝ,0≤B → 0<U → 1≤c →
    ∀S : Set ℝ,MeasurableSet S →
    (∀t : Space 4,∀y∈S,(1+‖t‖)^(n+5)*‖F (t,y)‖≤B*(1+c*U+|y|)^(-((n+A+2:ℕ):ℝ))) →
    Integrable (fun p : Space 4×ℝ => (1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖)
      (volume.prod (volume.restrict S)) ∧
    (∫p : Space 4×ℝ,(1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
      ∂volume.prod (volume.restrict S))≤C*B/U^A := by
  let vt : Space 4 → ℝ := fun t => 1/(1+‖t‖)^5
  let vy : ℝ → ℝ := fun y => 1/(1+|y|)^2
  have ht : Integrable vt := by
    have h : Integrable (fun t : Space 4 => (1+‖t‖)^(-((5:ℕ):ℝ))) :=
      integrable_one_add_norm (by norm_num)
    simpa only [vt,vy,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div] using h
  have hy : Integrable vy := by
    have h : Integrable (fun y : ℝ => (1+‖y‖)^(-((2:ℕ):ℝ))) :=
      integrable_one_add_norm (by norm_num)
    simpa only [vt,vy,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div,Real.norm_eq_abs] using h
  have htn : 0≤∫t,vt t := integral_nonneg (fun t => by dsimp [vt];positivity)
  have hyn : 0≤∫y,vy y := integral_nonneg (fun y => by dsimp [vy];positivity)
  refine ⟨(2+‖ρ‖)^n*(1+∫t,vt t)*(1+∫y,vy y),by positivity,?_⟩
  intro F hF B U c hB hU hc S hS hrad
  let W : Space 4×ℝ → ℝ := fun p => (1+‖verticalLine ρ p.1‖+|p.2|)^n*‖F p‖
  let K := (2+‖ρ‖)^n*B/U^A
  have hK : 0≤K := by dsimp [K];positivity
  have hcline : Continuous (verticalLine ρ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hW : Continuous W :=
    ((((continuous_const.add (hcline.comp continuous_fst).norm).add continuous_snd.abs).pow n).mul hF.norm)
  have hWn (p : Space 4×ℝ) : 0≤W p := by dsimp [W];positivity
  have hp (t : Space 4) (y : ℝ) (hyS : y∈S) : W (t,y)≤K*(vt t*vy y) := by
    have hr : (1+‖t‖)^n*‖F (t,y)‖≤B*(1+c*U+|y|)^(-((n+A+2:ℕ):ℝ))/(1+‖t‖)^5 := by
      apply (le_div_iff₀ (by positivity : 0<(1+‖t‖)^5)).mpr
      simpa only [pow_add,mul_assoc,mul_comm,mul_left_comm] using hrad t y hyS
    have hl := CoordinateRadialEnvelope.line_weight ρ ‖ρ‖ (norm_nonneg ρ) le_rfl t y n
    calc
      _ ≤ (2+‖ρ‖)^n*(1+|y|)^n*((1+‖t‖)^n*‖F (t,y)‖) := by
        simpa only [W,mul_assoc] using mul_le_mul_of_nonneg_right hl (norm_nonneg (F (t,y)))
      _ ≤ (2+‖ρ‖)^n*(1+|y|)^n*(B*(1+c*U+|y|)^(-((n+A+2:ℕ):ℝ))/(1+‖t‖)^5) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = ((2+‖ρ‖)^n*B/(1+‖t‖)^5)*((1+|y|)^n*(1+c*U+|y|)^(-((n+A+2:ℕ):ℝ))) := by ring
      _ ≤ ((2+‖ρ‖)^n*B/(1+‖t‖)^5)*((1/U^A)/(1+|y|)^2) :=
        mul_le_mul_of_nonneg_left (scalar_bound n A hU hc y) (by positivity)
      _ = _ := by dsimp [K,vt,vy];ring
  have hyS : ∀ᵐ p : Space 4×ℝ ∂volume.prod (volume.restrict S),p.2∈S :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd hS)).mpr
      (Filter.Eventually.of_forall (fun _ => ae_restrict_mem hS))
  have hg : Integrable (fun p : Space 4×ℝ => K*(vt p.1*vy p.2))
      (volume.prod (volume.restrict S)) := (ht.mul_prod hy.integrableOn).const_mul K
  have hi : Integrable W (volume.prod (volume.restrict S)) := hg.mono' hW.aestronglyMeasurable (by
    filter_upwards [hyS] with p hpS
    rw [Real.norm_of_nonneg (hWn p)]
    exact hp p.1 p.2 hpS)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫p : Space 4×ℝ,K*(vt p.1*vy p.2) ∂volume.prod (volume.restrict S) :=
      integral_mono_ae hi hg (by filter_upwards [hyS] with p hpS;exact hp p.1 p.2 hpS)
    _ = K*((∫t,vt t)*(∫y in S,vy y)) := by rw [integral_const_mul,integral_prod_mul]
    _ ≤ K*((∫t,vt t)*(∫y,vy y)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hy (Filter.Eventually.of_forall (fun y => by dsimp [vy];positivity))) htn) hK
    _ ≤ K*((1+∫t,vt t)*(1+∫y,vy y)) := mul_le_mul_of_nonneg_left (by nlinarith) hK
    _ = _ := by dsimp [K];ring

end DirichletWeylBound.VerticalUpperTailMass
