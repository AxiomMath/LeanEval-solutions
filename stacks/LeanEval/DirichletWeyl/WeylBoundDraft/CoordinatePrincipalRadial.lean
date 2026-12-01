module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactMellinScaleEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateProductEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CoordinatePrincipalRadial
open ProductMellin AnisotropicHMellin CoordinateIntegral

/-- Explicit scalar coefficient of the uniform coordinate-product principal envelope. -/
def coefficient (L : Fin 4 → ℝ) (a b y B : ℝ) : ℝ :=
  CompactMellinScaleEnvelope.scale L a b*(2+(|a|+|b|))^8*(1+|y|)^8*B

lemma coefficient_nonneg (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (a b y B : ℝ) (hB : 0≤B) :
    0≤coefficient L a b y B := by
  have hs := (CompactMellinScaleEnvelope.scale_pos L hL a b).le
  unfold coefficient
  positivity

/-- Genuine principal weight on each coordinate line has independent integrable
factors in the moving and remaining coordinates. -/
theorem point_bound (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (a b : ℝ) (ρ : Fin 4 → ℝ) (hρ : ∀i,ρ i∈Icc a b)
    (j : Fin 4) (u : Fin 3 → ℝ) (r R y B : ℝ) (N : ℕ) (hR : 0<R)
    (hr : R≤1+‖insert j r u‖)
    (hb : (1+‖insert j r u‖)^(14+N)*‖F (verticalLine ρ (insert j r u)) y‖≤B) :
    AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ (insert j r u)) y≤
      coefficient L a b y B/R^N/(1+|r|)^2/(1+‖u‖)^4 := by
  have hp := CoordinateProductEnvelope.bound j r R u 8 N 2 4 hR hr
    (fun t=>F (verticalLine ρ t) y) B (by simpa only [show 8+N+2+4=14+N by omega] using hb)
  exact (CompactMellinScaleEnvelope.weight_le L hL F a b ρ hρ _ y _ hp).trans_eq (by
    unfold coefficient
    ring)

lemma continuous_insert (j : Fin 4) : Continuous (fun p : ℝ×(Fin 3 → ℝ) => insert j p.1 p.2) :=
  (CoordinateIntegral.coordinateLinearEquiv j).toLinearMap.continuous_of_finiteDimensional

/-- Every actual vertical section or exterior tail is integrable with an explicit
inverse-radius mass, uniformly in the remaining coordinates. -/
theorem vertical_mass (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude)
    (a b : ℝ) (ρ : Fin 4 → ℝ) (hρ : ∀i,ρ i∈Icc a b)
    (j : Fin 4) (u : Fin 3 → ℝ) (R y B : ℝ) (N : ℕ) (hR : 0<R) (hB : 0≤B)
    (hF : Continuous (fun t : Space => F (verticalLine ρ t) y))
    (hb : ∀t : Space,(1+‖t‖)^(14+N)*‖F (verticalLine ρ t) y‖≤B)
    (S : Set ℝ) (hS : MeasurableSet S) (hSrad : ∀r∈S,R≤1+‖insert j r u‖) :
    IntegrableOn (fun r : ℝ => AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ (insert j r u)) y) S ∧
    (∫r in S,AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ (insert j r u)) y)≤
      (coefficient L a b y B/R^N/(1+‖u‖)^4)*(∫r : ℝ,1/(1+|r|)^2) := by
  let g : ℝ → ℝ := fun r=>1/(1+|r|)^2
  have hg : Integrable g := by
    have h : Integrable (fun r : ℝ=>(1+‖r‖)^(-((2:ℕ):ℝ))) := integrable_one_add_norm (by norm_num)
    simpa only [g,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div,Real.norm_eq_abs] using h
  let C := coefficient L a b y B/R^N/(1+‖u‖)^4
  have hC : 0≤C := by dsimp [C];exact div_nonneg (div_nonneg (coefficient_nonneg L hL a b y B hB) (by positivity)) (by positivity)
  let W : ℝ → ℝ := fun r=>AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ (insert j r u)) y
  have hI : Continuous (fun r : ℝ=>insert j r u) := (continuous_insert j).comp (continuous_id.prodMk continuous_const)
  have hW : Continuous W := by
    have hc := (ProductMellinShift.continuous_verticalLine ρ).comp hI
    have hf := hF.comp hI
    have hre (r : ℝ) (i : Fin 4) : (verticalLine ρ (insert j r u) i).re=ρ i := by simp [verticalLine]
    have h := (((continuous_const (y:=∏i,L i^(ρ i))).mul ((((continuous_const (y:=(1:ℝ))).add hc.norm).add (continuous_const (y:=|y|))).pow 8)).mul hf.norm)
    convert h using 1
    funext r
    simp only [W,AnisotropicPrincipalEnvelope.weight,hre,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Function.comp_apply]
  have hp (r : ℝ) (hr : r∈S) : W r≤C*g r := by
    exact (point_bound L hL F a b ρ hρ j u r R y B N hR (hSrad r hr) (hb _)).trans_eq (by dsimp [C,g];ring)
  have hn (r : ℝ) : 0≤W r := AnisotropicPrincipalEnvelope.weight_nonneg L hL F _ _
  have hi : IntegrableOn W S := (hg.integrableOn.const_mul C).mono' hW.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem hS] with r hr
    rw [Real.norm_of_nonneg (hn r)]
    exact hp r hr)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫r in S,C*g r := setIntegral_mono_on hi (hg.integrableOn.const_mul _) hS hp
    _ = C*(∫r in S,g r) := integral_const_mul _ _
    _ ≤ C*(∫r : ℝ,g r) := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hg (Filter.Eventually.of_forall (fun r=>by dsimp [g];positivity))) hC

end DirichletWeylBound.CoordinatePrincipalRadial
