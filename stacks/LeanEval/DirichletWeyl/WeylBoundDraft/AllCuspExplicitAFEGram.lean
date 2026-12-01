module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspWeightedAFECoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspExplicitAFEGram
open Classical Complex Set MeasureTheory CompactQuotientL2 AllCuspLogPackets
open AllCuspWeightedAFECoefficients
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma integrable_product (F G : DomainL2 q) (j : SingularCusp χ) (f g : ℝ→ℂ)
    (hf : (((AllCuspAFEProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f)
    (hg : (((AllCuspAFEProjection.coefficients χ hχ G) j).val : ℝ→ℂ)=ᵐ[volume] g) :
    Integrable (fun t=>conj (f t)*g t) := by
  apply (L2.integrable_inner (𝕜:=ℂ) ((AllCuspAFEProjection.coefficients χ hχ F) j).val
    ((AllCuspAFEProjection.coefficients χ hχ G) j).val).congr
  filter_upwards [hf,hg] with t ht hu
  rw [ht,hu,RCLike.inner_apply]
  exact mul_comm _ _

lemma coefficient_gram (F G : DomainL2 q) (f g : SingularCusp χ→ℝ→ℂ)
    (hf : ∀j,(((AllCuspAFEProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f j)
    (hg : ∀j,(((AllCuspAFEProjection.coefficients χ hχ G) j).val : ℝ→ℂ)=ᵐ[volume] g j) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ F) (AllCuspAFEProjection.coefficients χ hχ G)=
      ∫t : ℝ,∑j : SingularCusp χ,conj (f j t)*g j t := by
  rw [AllCuspAFEProjection.coefficient_inner,integral_finsetSum _
    (fun j _=>integrable_product χ hχ F G j (f j) (g j) (hf j) (hg j))]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards [hf j,hg j] with t ht hu
  rw [ht,hu,RCLike.inner_apply]
  exact mul_comm _ _

lemma integrable_square (F : DomainL2 q) (j : SingularCusp χ) (f : ℝ→ℂ)
    (hf : (((AllCuspAFEProjection.coefficients χ hχ F) j).val : ℝ→ℂ)=ᵐ[volume] f) :
    Integrable (fun t=>‖f t‖^2) := by
  have H := (integrable_product χ hχ F F j f f hf hf).re
  change Integrable (fun t=>(conj (f t)*f t).re) at H
  simpa only [Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re] using H

/-- Exact all-cusp LOW AFE density, in first-slot conjugation order. -/
def lowDensity (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  ∑j : SingularCusp χ,
    conj (lowValue χ T 2 (CubicAFEIndex.secondArgument p)
      (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j t)*
    lowValue χ T 1 (CubicAFEIndex.firstArgument p)
      (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j t

include hχ in
lemma low_integrable (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (lowDensity χ T p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (low_left_ae χ hχ T hT p j)
    (low_right_ae χ hχ T hT p j)

lemma low_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.leftVector T hT χ p))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.rightVector T hT χ p))=
      ∫t : ℝ,lowDensity χ T p t :=
  coefficient_gram χ hχ _ _ _ _ (low_left_ae χ hχ T hT p)
    (low_right_ae χ hχ T hT p)

include hχ in
lemma low_remainder_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalWeightedAFETrace.leftVector T hT χ p))
      (OriginalPoincareParseval.remainder χ (OriginalWeightedAFETrace.rightVector T hT χ p))=
      ∫t : ℝ,lowDensity χ T p t := by
  rw [AllCuspFullPositiveCompleteness.remainder_inner χ hχ,low_gram]

lemma low_zero_nonpositive (T : ℝ) (p : EisensteinAFE.CubicIndex q) {t : ℝ} (ht : t≤0) :
    lowDensity χ T p t=0 := by
  simp only [lowDensity,lowValue,AllCuspProfileBesselCoefficients.value,not_lt.mpr ht,ite_false,map_zero,mul_zero,Finset.sum_const_zero]

lemma low_gram_positive (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.leftVector T hT χ p))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.rightVector T hT χ p))=
      ∫t in Ioi (0:ℝ),lowDensity χ T p t := by
  rw [low_gram]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with t ht
  exact low_zero_nonpositive χ T p (le_of_not_gt ht)

include hχ in
/-- Only finite cubic Fubini is used; no infinite arithmetic summability or sign is inferred. -/
lemma low_finite_integrable (T : ℝ) (hT : 0<T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    Integrable (fun t : ℝ=>∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*lowDensity χ T p t) := by
  apply integrable_finsetSum
  intro p _
  exact (low_integrable χ hχ T hT p).const_mul _

lemma low_finite_gram (T : ℝ) (hT : 0<T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*
      inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.leftVector T hT χ p))
        (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*lowDensity χ T p t := by
  rw [integral_finsetSum _ (fun p _=>(low_integrable χ hχ T hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [low_gram,integral_const_mul]

/-- Exact all-cusp LOW even AFE density, in first-slot conjugation order. -/
def lowEvenDensity (T : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  ∑j : SingularCusp χ,
    conj (lowEvenValue χ T 2 (CubicAFEIndex.secondArgument p)
      (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j t)*
    lowEvenValue χ T 1 (CubicAFEIndex.firstArgument p)
      (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j t

include hχ in
lemma low_even_integrable (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (lowEvenDensity χ T p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (low_left_even_ae χ hχ T hT p j)
    (low_right_even_ae χ hχ T hT p j)

lemma low_even_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t : ℝ,lowEvenDensity χ T p t :=
  coefficient_gram χ hχ _ _ _ _ (low_left_even_ae χ hχ T hT p)
    (low_right_even_ae χ hχ T hT p)

include hχ in
lemma low_even_remainder_gram (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
      (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t : ℝ,lowEvenDensity χ T p t := by
  rw [AllCuspFullPositiveCompleteness.remainder_inner χ hχ,low_even_gram]

lemma low_even_zero_nonpositive (T : ℝ) (p : EisensteinAFE.CubicIndex q) {t : ℝ} (ht : t≤0) :
    lowEvenDensity χ T p t=0 := by
  simp only [lowEvenDensity,lowEvenValue,AllCuspProfileBesselCoefficients.evenValue,not_lt.mpr ht,ite_false,map_zero,mul_zero,Finset.sum_const_zero]

lemma low_even_gram_positive (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p)))=
      ∫t in Ioi (0:ℝ),lowEvenDensity χ T p t := by
  rw [low_even_gram]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with t ht
  exact low_even_zero_nonpositive χ T p (le_of_not_gt ht)

include hχ in
/-- Only finite cubic Fubini is used; no infinite arithmetic summability or sign is inferred. -/
lemma low_even_finite_integrable (T : ℝ) (hT : 0<T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    Integrable (fun t : ℝ=>∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*lowEvenDensity χ T p t) := by
  apply integrable_finsetSum
  intro p _
  exact (low_even_integrable χ hχ T hT p).const_mul _

lemma low_even_finite_gram (T : ℝ) (hT : 0<T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*
      inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p)))
        (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p))))=
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*lowEvenDensity χ T p t := by
  rw [integral_finsetSum _ (fun p _=>(low_even_integrable χ hχ T hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [low_even_gram,integral_const_mul]

/-- Exact all-cusp SHORT AFE density, in first-slot conjugation order. -/
def shortDensity (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  ∑j : SingularCusp χ,
    conj (shortValue χ T Δ 2 (CubicAFEIndex.secondArgument p)
      (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j t)*
    shortValue χ T Δ 1 (CubicAFEIndex.firstArgument p)
      (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j t

include hχ in
lemma short_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (shortDensity χ T Δ p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (short_left_ae χ hχ T Δ hΔ hT p j)
    (short_right_ae χ hχ T Δ hΔ hT p j)

lemma short_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))=
      ∫t : ℝ,shortDensity χ T Δ p t :=
  coefficient_gram χ hχ _ _ _ _ (short_left_ae χ hχ T Δ hΔ hT p)
    (short_right_ae χ hχ T Δ hΔ hT p)

include hχ in
lemma short_remainder_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))
      (OriginalPoincareParseval.remainder χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))=
      ∫t : ℝ,shortDensity χ T Δ p t := by
  rw [AllCuspFullPositiveCompleteness.remainder_inner χ hχ,short_gram]

lemma short_zero_nonpositive (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) {t : ℝ} (ht : t≤0) :
    shortDensity χ T Δ p t=0 := by
  simp only [shortDensity,shortValue,AllCuspProfileBesselCoefficients.value,not_lt.mpr ht,ite_false,map_zero,mul_zero,Finset.sum_const_zero]

lemma short_gram_positive (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))=
      ∫t in Ioi (0:ℝ),shortDensity χ T Δ p t := by
  rw [short_gram]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with t ht
  exact short_zero_nonpositive χ T Δ p (le_of_not_gt ht)

include hχ in
/-- Only finite cubic Fubini is used; no infinite arithmetic summability or sign is inferred. -/
lemma short_finite_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    Integrable (fun t : ℝ=>∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*shortDensity χ T Δ p t) := by
  apply integrable_finsetSum
  intro p _
  exact (short_integrable χ hχ T Δ hΔ hT p).const_mul _

lemma short_finite_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*
      inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))
        (AllCuspAFEProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*shortDensity χ T Δ p t := by
  rw [integral_finsetSum _ (fun p _=>(short_integrable χ hχ T Δ hΔ hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [short_gram,integral_const_mul]

/-- Exact all-cusp SHORT even AFE density, in first-slot conjugation order. -/
def shortEvenDensity (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) (t : ℝ) : ℂ :=
  ∑j : SingularCusp χ,
    conj (shortEvenValue χ T Δ 2 (CubicAFEIndex.secondArgument p)
      (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j t)*
    shortEvenValue χ T Δ 1 (CubicAFEIndex.firstArgument p)
      (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j t

include hχ in
lemma short_even_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    Integrable (shortEvenDensity χ T Δ p) := by
  apply integrable_finsetSum
  intro j _
  exact integrable_product χ hχ _ _ j _ _ (short_left_even_ae χ hχ T Δ hΔ hT p j)
    (short_right_even_ae χ hχ T Δ hΔ hT p j)

lemma short_even_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t : ℝ,shortEvenDensity χ T Δ p t :=
  coefficient_gram χ hχ _ _ _ _ (short_left_even_ae χ hχ T Δ hΔ hT p)
    (short_right_even_ae χ hχ T Δ hΔ hT p)

include hχ in
lemma short_even_remainder_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
      (OriginalPoincareParseval.remainder χ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t : ℝ,shortEvenDensity χ T Δ p t := by
  rw [AllCuspFullPositiveCompleteness.remainder_inner χ hχ,short_even_gram]

lemma short_even_zero_nonpositive (T Δ : ℝ) (p : EisensteinAFE.CubicIndex q) {t : ℝ} (ht : t≤0) :
    shortEvenDensity χ T Δ p t=0 := by
  simp only [shortEvenDensity,shortEvenValue,AllCuspProfileBesselCoefficients.evenValue,not_lt.mpr ht,ite_false,map_zero,mul_zero,Finset.sum_const_zero]

lemma short_even_gram_positive (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) :
    inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
      (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)))=
      ∫t in Ioi (0:ℝ),shortEvenDensity χ T Δ p t := by
  rw [short_even_gram]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [] with t ht
  exact short_even_zero_nonpositive χ T Δ p (le_of_not_gt ht)

include hχ in
/-- Only finite cubic Fubini is used; no infinite arithmetic summability or sign is inferred. -/
lemma short_even_finite_integrable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    Integrable (fun t : ℝ=>∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*shortEvenDensity χ T Δ p t) := by
  apply integrable_finsetSum
  intro p _
  exact (short_even_integrable χ hχ T Δ hΔ hT p).const_mul _

lemma short_even_finite_gram (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*
      inner ℂ (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)))
        (AllCuspAFEProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))))=
      ∫t : ℝ,∑p∈s,(CubicAFEIndex.denominator p:ℂ)⁻¹*shortEvenDensity χ T Δ p t := by
  rw [integral_finsetSum _ (fun p _=>(short_even_integrable χ hχ T Δ hΔ hT p).const_mul _)]
  apply Finset.sum_congr rfl
  intro p _
  rw [short_even_gram,integral_const_mul]

end DirichletWeylBound.AllCuspExplicitAFEGram
