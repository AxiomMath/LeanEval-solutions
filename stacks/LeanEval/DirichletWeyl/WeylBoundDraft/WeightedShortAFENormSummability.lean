module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEWeightedShortVectorBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicAFEPositiveMajorant
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedShortAFETrace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFENormSummability
open MeasureTheory CubicAFEIndex OriginalWeightedShortAFETrace

/-- Exact actual vector products over the genuine cubic AFE denominator have the four-power majorant. -/
theorem majorant (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (q : ℕ) [NeZero q] :
    ∃C : ℝ,0≤C ∧ ∀(χ : DirichletCharacter ℂ q)(p : EisensteinAFE.CubicIndex q),
      ‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖/denominator p≤C*CubicAFEPositiveMajorant.weight p := by
  obtain ⟨A,hA,hb⟩ := AFEWeightedShortVectorBound.bound T Δ hΔ hT 1 (by norm_num) q
  obtain ⟨B,hB,hc⟩ := AFEWeightedShortVectorBound.bound T Δ hΔ hT 2 (by norm_num) q
  refine ⟨A*B*(4*(q:ℝ)^6),by positivity,?_⟩
  intro χ p
  have hr := hb χ (firstArgument p) (firstArgument_pos p) (right p) (right_pos p)
  have hl := hc χ (secondArgument p) (secondArgument_pos p) (left p) (left_pos p)
  change ‖rightVector T Δ hΔ hT χ p‖≤_ at hr
  change ‖leftVector T Δ hΔ hT χ p‖≤_ at hl
  calc
    _ ≤ (A*(1+(right p:ℝ))*(firstArgument p)^(-2:ℝ))*
        (B*(1+(left p:ℝ))*(secondArgument p)^(-2:ℝ))/denominator p := by
      apply div_le_div_of_nonneg_right _ (denominator_pos p).le
      exact mul_le_mul hr hl (norm_nonneg _) ((norm_nonneg _).trans hr)
    _ = (A*B)*(((1+(right p:ℝ))*(firstArgument p)^(-2:ℝ))*
        ((1+(left p:ℝ))*(secondArgument p)^(-2:ℝ))/denominator p) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (CubicAFEPositiveMajorant.argument_bound p) (mul_nonneg hA hB)).trans_eq (by ring)

/-- Genuine norm-product summability supplies the missing full arithmetic Hilbert bound. -/
theorem summable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Summable (fun p : EisensteinAFE.CubicIndex q =>
      ‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖/denominator p) := by
  obtain ⟨C,hC,hb⟩ := majorant T Δ hΔ hT q
  exact ((CubicAFEPositiveMajorant.summable q).mul_left C).of_nonneg_of_le
    (fun p => div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (denominator_pos p).le) (hb χ)

/-- The literal factor-four cubic AFE coefficient is absolutely norm-summable with the actual vectors. -/
theorem summable_coefficient (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Summable (fun p : EisensteinAFE.CubicIndex q =>
      ‖(4:ℂ)/(denominator p:ℂ)‖*‖rightVector T Δ hΔ hT χ p‖*‖leftVector T Δ hΔ hT χ p‖) := by
  refine ((summable T Δ hΔ hT χ).mul_left 4).congr fun p => ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominator_pos p)]
  norm_num
  ring

/-- Applying any two bounded maps preserves absolute summability of the genuine arithmetic pairings. -/
theorem summable_inner (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : CompactQuotientL2.DomainL2 q →L[ℂ] E) :
    Summable (fun p : EisensteinAFE.CubicIndex q =>
      ‖inner ℂ (A (leftVector T Δ hΔ hT χ p)) (B (rightVector T Δ hΔ hT χ p))/(denominator p:ℂ)‖) := by
  apply ((summable T Δ hΔ hT χ).mul_left (‖A‖*‖B‖)).of_nonneg_of_le (fun p => norm_nonneg _)
  intro p
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (denominator_pos p)]
  calc
    _ ≤ (‖A‖*‖leftVector T Δ hΔ hT χ p‖)*(‖B‖*‖rightVector T Δ hΔ hT χ p‖)/denominator p := by
      apply div_le_div_of_nonneg_right _ (denominator_pos p).le
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (A.le_opNorm _) (B.le_opNorm _)
        (norm_nonneg _) (by positivity))
    _ = _ := by ring

end DirichletWeylBound.WeightedShortAFENormSummability
