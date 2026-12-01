module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPrincipalEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoordinateRadialEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CompactMellinScaleEnvelope
open ProductMellin AnisotropicHMellin

/-- One explicit scale envelope on the entire closed rectangle of real contours. -/
def scale (L : Fin 4 → ℝ) (a b : ℝ) : ℝ := ∏i,(L i^a+L i^b)

theorem scale_pos (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (a b : ℝ) : 0<scale L a b :=
  Finset.prod_pos (fun i _=>add_pos (Real.rpow_pos_of_pos (hL i) _) (Real.rpow_pos_of_pos (hL i) _))

theorem product_le (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (a b : ℝ)
    (ρ : Fin 4 → ℝ) (hρ : ∀i,ρ i∈Icc a b) : (∏i,L i^(ρ i))≤scale L a b := by
  apply Finset.prod_le_prod₀ (fun i _=>Real.rpow_nonneg (hL i).le _)
  intro i _
  by_cases hi : 1≤L i
  · exact (Real.rpow_le_rpow_of_exponent_le hi (hρ i).2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (hL i).le _))
  · exact (Real.rpow_le_rpow_of_exponent_ge (hL i) (le_of_not_ge hi) (hρ i).1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hL i).le _))

theorem real_norm_le (a b : ℝ) (ρ : Fin 4 → ℝ) (hρ : ∀i,ρ i∈Icc a b) :
    ‖ρ‖≤|a|+|b| := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith [(hρ i).1,neg_abs_le a,abs_nonneg b]
  · linarith [(hρ i).2,le_abs_self b,abs_nonneg a]

/-- The genuine degree-eight principal F weight reduces to radial weight uniformly
on a closed real rectangle; every physical Mellin scale is retained explicitly. -/
theorem weight_le (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (F : Amplitude) (a b : ℝ)
    (ρ : Fin 4 → ℝ) (hρ : ∀i,ρ i∈Icc a b) (t : Space) (y B : ℝ)
    (hb : (1+‖t‖)^8*‖F (verticalLine ρ t) y‖≤B) :
    AnisotropicPrincipalEnvelope.weight L F (verticalLine ρ t) y≤
      scale L a b*(2+(|a|+|b|))^8*(1+|y|)^8*B := by
  have hp := product_le L hL a b ρ hρ
  have hl := CoordinateRadialEnvelope.line_weight ρ (|a|+|b|) (by positivity)
    (real_norm_le a b ρ hρ) t y 8
  have hs : 0≤scale L a b := (scale_pos L hL a b).le
  have hre (i : Fin 4) : (verticalLine ρ t i).re=ρ i := by simp [verticalLine]
  unfold AnisotropicPrincipalEnvelope.weight
  simp only [hre]
  calc
    _ ≤ scale L a b*((2+(|a|+|b|))^8*(1+|y|)^8*(1+‖t‖)^8)*‖F (verticalLine ρ t) y‖ := by
      gcongr
    _ = (scale L a b*(2+(|a|+|b|))^8*(1+|y|)^8)*((1+‖t‖)^8*‖F (verticalLine ρ t) y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end DirichletWeylBound.CompactMellinScaleEnvelope
