module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BilinearAbsoluteBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteSpectralCutoffTrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalBilinearNormBounds
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity OriginalCubicSpectralBasis
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Actual even cusp cross coefficients have absolute mass at most the ambient norm product. -/
lemma cusp (B : Basis χ) (F G : DomainL2 q) :
    (∑'k,‖OriginalEvenBilinear.cuspProduct B F G k‖)≤‖F‖*‖G‖ := by
  have H := BilinearAbsoluteBounds.cusp (CuspidalZeroModeClosed.closedSubmodule χ) B.e
    (evenPart χ F) (evenPart χ G)
  simpa only [OriginalEvenBilinear.cuspProduct_eq,ClosedSubspaceParseval.coefficient,
    OriginalPoincareParseval.coefficient] using H.trans
    (mul_le_mul (OriginalEvenHilbert.norm_even_le χ F) (OriginalEvenHilbert.norm_even_le χ G)
      (norm_nonneg _) (norm_nonneg _))

/-- The original selected projection is a contraction, directly from its orthogonal decomposition. -/
lemma projection_norm (hχ : χ^2≠1) (F : DomainL2 q) :
    ‖OriginalFrickeChannel.projection χ hχ F‖≤‖F‖ := by
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (IsometricChannelDecomposition.norm_sq_projection_le (OriginalFrickeChannel.channel χ hχ) F)

/-- Exact standard-coordinate selected square mass is 2pi times the projected norm squared. -/
lemma integral_sq (hχ : χ^2≠1) (F : DomainL2 q) :
    (∫t:ℝ,‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2)=
      (2*Real.pi)*‖OriginalFrickeChannel.projection χ hχ F‖^2 := by
  have H := OriginalFrickeChannel.integral_norm_sq χ hχ F
  have hpi : 2*Real.pi≠0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  rw [eq_comm,←div_eq_inv_mul] at H
  exact (div_eq_iff hpi).mp H |>.trans (mul_comm _ _)

/-- The actual selected density has finite L1 mass with its precise 2pi normalization. -/
lemma continuous (hχ : χ^2≠1) (F G : DomainL2 q) :
    (∫t:ℝ,‖FiniteSpectralCutoffTrace.density χ hχ F G t‖)≤(2*Real.pi)*(‖F‖*‖G‖) := by
  have H := BilinearAbsoluteBounds.integral_norm_inner
    (OriginalFrickeChannel.standardTransform χ hχ F) (OriginalFrickeChannel.standardTransform χ hχ G)
    (OriginalFrickeChannel.integrable_norm_sq χ hχ F) (OriginalFrickeChannel.integrable_norm_sq χ hχ G)
  rw [integral_sq hχ F,integral_sq hχ G] at H
  simp only [Real.sqrt_mul (show 0≤2*Real.pi by positivity),Real.sqrt_sq_eq_abs,abs_norm] at H
  have he : Real.sqrt (2*Real.pi)*‖OriginalFrickeChannel.projection χ hχ F‖*
      (Real.sqrt (2*Real.pi)*‖OriginalFrickeChannel.projection χ hχ G‖)=
      (2*Real.pi)*(‖OriginalFrickeChannel.projection χ hχ F‖*‖OriginalFrickeChannel.projection χ hχ G‖) := by
    calc
      _ = (Real.sqrt (2*Real.pi))^2*(‖OriginalFrickeChannel.projection χ hχ F‖*‖OriginalFrickeChannel.projection χ hχ G‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (show 0≤2*Real.pi by positivity)]
  rw [he] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (projection_norm hχ F) (projection_norm hχ G) (norm_nonneg _) (norm_nonneg _)) (by positivity))

/-- The genuine residual is an orthogonal remainder and is a contraction. -/
lemma residual_norm (B : Basis χ) (hχ : χ^2≠1) (F : DomainL2 q) :
    ‖OriginalFrickeChannelParseval.residual χ hχ F‖≤‖F‖ := by
  have H := OriginalFrickeChannelParseval.norm_sq_identity χ hχ B.e F
  have hc : 0≤∑'k,‖OriginalPoincareParseval.coefficient χ B.e F k‖^2 := tsum_nonneg (fun _ => sq_nonneg _)
  have hs : 0≤(2*Real.pi)⁻¹*(∫t:ℝ,‖OriginalFrickeChannel.standardTransform χ hχ F t‖^2) :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith

lemma residual (B : Basis χ) (hχ : χ^2≠1) (F G : DomainL2 q) :
    ‖inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ G))
      (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ F))‖≤‖F‖*‖G‖ := by
  apply (norm_inner_le_norm _ _).trans
  rw [mul_comm ‖F‖]
  exact mul_le_mul ((residual_norm B hχ _).trans (OriginalEvenHilbert.norm_even_le χ G))
    ((residual_norm B hχ _).trans (OriginalEvenHilbert.norm_even_le χ F)) (norm_nonneg _) (norm_nonneg _)

omit [NeZero q] in
/-- The full half(same+reflected) geometric pairing obeys the actual even-projection norm bound. -/
lemma geometry (F G : DomainL2 q) :
    ‖(inner ℂ G F+inner ℂ G (OriginalReflection.operator χ F))/2‖≤‖F‖*‖G‖ := by
  rw [←OriginalEvenBilinear.half_inner]
  apply (norm_inner_le_norm _ _).trans
  rw [mul_comm ‖F‖]
  exact mul_le_mul (OriginalEvenHilbert.norm_even_le χ G) (OriginalEvenHilbert.norm_even_le χ F)
    (norm_nonneg _) (norm_nonneg _)

end DirichletWeylBound.OriginalBilinearNormBounds
