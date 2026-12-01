module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticReflectedGram
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundedL2Multiplier
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticSpectralReflection
open Complex MeasureTheory
open scoped ComplexConjugate FourierTransform
abbrev H := Lp ℂ 2 (volume : Measure ℝ)

/-- Reflection on the original Lebesgue L2 frequency space. -/
def reflect : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg (volume : Measure ℝ))

lemma reflect_ae (F : H) : (reflect F : ℝ → ℂ) =ᵐ[volume] fun t => F (-t) :=
  Lp.coeFn_compMeasurePreserving F (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- Genuine conjugated scattering multiplier followed by frequency reflection. -/
def operator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) : H →L[ℂ] H :=
  (BoundedL2Multiplier.operator volume (fun t => conj (QuadraticReflectedGram.scattering q t))
    ((QuadraticReflectedGram.continuous_scattering q (NeZero.ne q)).star.aestronglyMeasurable)
    (by norm_num : (0:ℝ)≤1)
    (fun t => by rw [norm_conj]; exact QuadraticReflectedGram.norm_scattering χ hχ t)).comp
    reflect.toContinuousLinearMap

lemma operator_ae {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (F : H) :
    (operator χ hχ F : ℝ → ℂ) =ᵐ[volume]
      fun t => conj (QuadraticReflectedGram.scattering q t) * F (-t) := by
  filter_upwards [BoundedL2Multiplier.operator_ae volume
    (fun t => conj (QuadraticReflectedGram.scattering q t))
    ((QuadraticReflectedGram.continuous_scattering q (NeZero.ne q)).star.aestronglyMeasurable)
    (by norm_num : (0:ℝ)≤1)
    (fun t => by rw [norm_conj]; exact QuadraticReflectedGram.norm_scattering χ hχ t)
    (reflect F), reflect_ae F] with t ht hr
  exact ht.trans (congrArg (fun z => conj (QuadraticReflectedGram.scattering q t) * z) hr)

lemma norm_operator_apply {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (F : H) :
    ‖operator χ hχ F‖ ≤ ‖F‖ := by
  have hb := BoundedL2Multiplier.norm_value volume
    (fun t => conj (QuadraticReflectedGram.scattering q t))
    ((QuadraticReflectedGram.continuous_scattering q (NeZero.ne q)).star.aestronglyMeasurable)
    (by norm_num : (0:ℝ)≤1)
    (fun t => by rw [norm_conj]; exact QuadraticReflectedGram.norm_scattering χ hχ t) (reflect F)
  change ‖operator χ hχ F‖ ≤ 1 * ‖reflect F‖ at hb
  simpa only [one_mul, reflect.norm_map] using hb

/-- Exact reflected pairing on all L2 representatives. -/
lemma inner_operator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (F G : H) :
    inner ℂ (operator χ hχ F) G =
      ∫ t : ℝ, (G t * conj (F (-t))) * QuadraticReflectedGram.scattering q t := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [operator_ae χ hχ F] with t ht
  rw [ht, RCLike.inner_apply, map_mul, conj_conj]
  ring

lemma integrable_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (F G : H) :
    Integrable (fun t : ℝ => (G t * conj (F (-t))) * QuadraticReflectedGram.scattering q t) := by
  apply (L2.integrable_inner (𝕜:=ℂ) (operator χ hχ F) G).congr
  filter_upwards [operator_ae χ hχ F] with t ht
  rw [ht, RCLike.inner_apply, map_mul, conj_conj]
  ring

end DirichletWeylBound.QuadraticSpectralReflection
