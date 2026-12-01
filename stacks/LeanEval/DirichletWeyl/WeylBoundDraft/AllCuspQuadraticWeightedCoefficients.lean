module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspWeightedAFECoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticProfileCoefficients

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticWeightedCoefficients
open Classical Complex Set MeasureTheory AllCuspLogPackets
open AllCuspWeightedAFECoefficients AllCuspQuadraticProfileCoefficients
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

variable (hχ : χ^2=1)

lemma low_ae (T : ℝ) (hT : 0<T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedAFEVector.vector T hT χ d hd x hx n hn)) j).val : ℝ→ℂ)=ᵐ[volume]
      lowValue χ T d x n hn j := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ d hd x hx
  have hi (t : ℝ) := OriginalWeightedAFEVector.integrable_real T hT χ d hd x hx t
  simp only [OriginalKLAFEWeightedLow.seed_eq T hT χ d hd x hx] at hi
  have H := profile_ae χ hχ
    (OriginalKLAFEWeightedLow.profile T hT χ d hd x hx) (OriginalKLAFEWeightedLow.profile T hT χ d hd x hx).continuous
    (OriginalWeightedAFEVector.moment T hT χ d hd x hx) hC hb
    (OriginalWeightedAFEVector.energy T hT χ d hd x hx) hi n hn j
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ d hd x hx,
    OriginalKLAFEWeightedLow.transform T hT χ d hd x hx,
    OriginalWeightedAFEVector.vector,lowValue] using H

include hχ in
lemma low_memLp (T : ℝ) (hT : 0<T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    MemLp (lowValue χ T d x n hn j) 2 volume :=
  (memLp_congr_ae (low_ae χ hχ T hT d hd x hx n hn j)).mp (Lp.memLp _)

lemma low_even_ae (T : ℝ) (hT : 0<T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFEVector.vector T hT χ d hd x hx n hn))) j).val : ℝ→ℂ)=ᵐ[volume]
      lowEvenValue χ T d x n hn j := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ d hd x hx
  have hi (t : ℝ) := OriginalWeightedAFEVector.integrable_real T hT χ d hd x hx t
  simp only [OriginalKLAFEWeightedLow.seed_eq T hT χ d hd x hx] at hi
  have H := profile_even_ae χ hχ
    (OriginalKLAFEWeightedLow.profile T hT χ d hd x hx) (OriginalKLAFEWeightedLow.profile T hT χ d hd x hx).continuous
    (OriginalWeightedAFEVector.moment T hT χ d hd x hx) hC hb
    (OriginalWeightedAFEVector.energy T hT χ d hd x hx) hi n hn j
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ d hd x hx,
    OriginalKLAFEWeightedLow.transform T hT χ d hd x hx,
    OriginalWeightedAFEVector.vector,lowEvenValue] using H

include hχ in
lemma low_even_memLp (T : ℝ) (hT : 0<T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    MemLp (lowEvenValue χ T d x n hn j) 2 volume :=
  (memLp_congr_ae (low_even_ae χ hχ T hT d hd x hx n hn j)).mp (Lp.memLp _)

lemma low_left_ae (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedAFETrace.leftVector T hT χ p)) j).val : ℝ→ℂ)=ᵐ[volume]
      lowValue χ T 2 (CubicAFEIndex.secondArgument p)
        (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j :=
  low_ae χ hχ T hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p) j

lemma low_left_even_ae (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.leftVector T hT χ p))) j).val : ℝ→ℂ)=ᵐ[volume]
      lowEvenValue χ T 2 (CubicAFEIndex.secondArgument p)
        (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j :=
  low_even_ae χ hχ T hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p) j

lemma low_right_ae (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedAFETrace.rightVector T hT χ p)) j).val : ℝ→ℂ)=ᵐ[volume]
      lowValue χ T 1 (CubicAFEIndex.firstArgument p)
        (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j :=
  low_ae χ hχ T hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p) j

lemma low_right_even_ae (T : ℝ) (hT : 0<T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedAFETrace.rightVector T hT χ p))) j).val : ℝ→ℂ)=ᵐ[volume]
      lowEvenValue χ T 1 (CubicAFEIndex.firstArgument p)
        (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j :=
  low_even_ae χ hχ T hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p) j

lemma short_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ d hd x hx n hn)) j).val : ℝ→ℂ)=ᵐ[volume]
      shortValue χ T Δ d x n hn j := by
  obtain ⟨C,hC,hb⟩ := OriginalWeightedShortAFEVector.global_bound T Δ hΔ hT χ d hd x hx
  have hi (t : ℝ) := OriginalWeightedShortAFEVector.integrable_real T Δ hΔ hT χ d hd x hx t
  simp only [OriginalWeightedShortAFEVector.seed_eq T Δ hΔ hT χ d hd x hx] at hi
  have H := profile_ae χ hχ
    (OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ d hd x hx) (OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ d hd x hx).continuous
    (OriginalWeightedShortAFEVector.moment T Δ hΔ hT χ d hd x hx) hC hb
    (OriginalWeightedShortAFEVector.energy T Δ hΔ hT χ d hd x hx) hi n hn j
  simpa only [←OriginalWeightedShortAFEVector.seed_eq T Δ hΔ hT χ d hd x hx,
    OriginalKLAFEWeightedShort.real_transform χ d hd x hx hΔ hT,
    OriginalWeightedShortAFEVector.vector,shortValue] using H

include hχ in
lemma short_memLp (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    MemLp (shortValue χ T Δ d x n hn j) 2 volume :=
  (memLp_congr_ae (short_ae χ hχ T Δ hΔ hT d hd x hx n hn j)).mp (Lp.memLp _)

lemma short_even_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFEVector.vector T Δ hΔ hT χ d hd x hx n hn))) j).val : ℝ→ℂ)=ᵐ[volume]
      shortEvenValue χ T Δ d x n hn j := by
  obtain ⟨C,hC,hb⟩ := OriginalWeightedShortAFEVector.global_bound T Δ hΔ hT χ d hd x hx
  have hi (t : ℝ) := OriginalWeightedShortAFEVector.integrable_real T Δ hΔ hT χ d hd x hx t
  simp only [OriginalWeightedShortAFEVector.seed_eq T Δ hΔ hT χ d hd x hx] at hi
  have H := profile_even_ae χ hχ
    (OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ d hd x hx) (OriginalWeightedShortAFEVector.profile T Δ hΔ hT χ d hd x hx).continuous
    (OriginalWeightedShortAFEVector.moment T Δ hΔ hT χ d hd x hx) hC hb
    (OriginalWeightedShortAFEVector.energy T Δ hΔ hT χ d hd x hx) hi n hn j
  simpa only [←OriginalWeightedShortAFEVector.seed_eq T Δ hΔ hT χ d hd x hx,
    OriginalKLAFEWeightedShort.real_transform χ d hd x hx hΔ hT,
    OriginalWeightedShortAFEVector.vector,shortEvenValue] using H

include hχ in
lemma short_even_memLp (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (d : ℕ) (hd : 1≤d) (x : ℝ) (hx : 0<x)
    (n : ℕ) (hn : 0<n) (j : SingularCusp χ) :
    MemLp (shortEvenValue χ T Δ d x n hn j) 2 volume :=
  (memLp_congr_ae (short_even_ae χ hχ T Δ hΔ hT d hd x hx n hn j)).mp (Lp.memLp _)

lemma short_left_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p)) j).val : ℝ→ℂ)=ᵐ[volume]
      shortValue χ T Δ 2 (CubicAFEIndex.secondArgument p)
        (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j :=
  short_ae χ hχ T Δ hΔ hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p) j

lemma short_left_even_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.leftVector T Δ hΔ hT χ p))) j).val : ℝ→ℂ)=ᵐ[volume]
      shortEvenValue χ T Δ 2 (CubicAFEIndex.secondArgument p)
        (CubicAFEIndex.left p) (CubicAFEIndex.left_pos p) j :=
  short_even_ae χ hχ T Δ hΔ hT 2 (by norm_num) _ (CubicAFEIndex.secondArgument_pos p) _ (CubicAFEIndex.left_pos p) j

lemma short_right_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p)) j).val : ℝ→ℂ)=ᵐ[volume]
      shortValue χ T Δ 1 (CubicAFEIndex.firstArgument p)
        (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j :=
  short_ae χ hχ T Δ hΔ hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p) j

lemma short_right_even_ae (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) (p : EisensteinAFE.CubicIndex q) (j : SingularCusp χ) :
    (((AllCuspQuadraticProjection.coefficients χ hχ (OriginalReflectionParity.evenPart χ (OriginalWeightedShortAFETrace.rightVector T Δ hΔ hT χ p))) j).val : ℝ→ℂ)=ᵐ[volume]
      shortEvenValue χ T Δ 1 (CubicAFEIndex.firstArgument p)
        (CubicAFEIndex.right p) (CubicAFEIndex.right_pos p) j :=
  short_even_ae χ hχ T Δ hΔ hT 1 (by norm_num) _ (CubicAFEIndex.firstArgument_pos p) _ (CubicAFEIndex.right_pos p) j

end DirichletWeylBound.AllCuspQuadraticWeightedCoefficients
