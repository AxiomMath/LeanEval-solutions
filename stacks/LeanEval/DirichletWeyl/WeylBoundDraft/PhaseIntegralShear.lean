module

import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PhaseIntegralShear
open Complex Real MeasureTheory

@[expose] def direction : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-1,-1,-1,1]

@[expose] def translate (u : EuclideanSpace ℝ (Fin 4)) (t : ℝ) : EuclideanSpace ℝ (Fin 4) := u+t • direction

lemma translate_translate (u : EuclideanSpace ℝ (Fin 4)) (s t : ℝ) :
    translate (translate u s) t = translate u (s+t) := by
  simp [translate,add_smul,add_assoc]

@[simp] lemma translate_zero (u : EuclideanSpace ℝ (Fin 4)) : translate u 0 = u := by simp [translate]

lemma norm_translate_le (u : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    1+‖translate u t‖ ≤ (1+‖direction‖)*(1+‖u‖)*(1+|t|) := by
  have h := norm_add_le u (t • direction)
  rw [norm_smul,Real.norm_eq_abs] at h
  dsimp only [translate]
  nlinarith [norm_nonneg u,norm_nonneg direction,abs_nonneg t,
    mul_nonneg (norm_nonneg u) (abs_nonneg t),
    mul_nonneg (norm_nonneg direction) (mul_nonneg (norm_nonneg u) (abs_nonneg t))]

/-- An involution combines t ↦ -t with the exact signed spectral translation. -/
@[expose] def equivalence : (ℝ × EuclideanSpace ℝ (Fin 4)) ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin 4)) where
  toFun p := (-p.1,translate p.2 p.1)
  invFun p := (-p.1,translate p.2 p.1)
  left_inv := by intro p; ext <;> simp [translate_translate]
  right_inv := by intro p; ext <;> simp [translate_translate]
  measurable_toFun := by
    change Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (-p.1,translate p.2 p.1))
    unfold translate
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (-p.1,translate p.2 p.1))
    unfold translate
    fun_prop

lemma equivalence_apply (p : ℝ × EuclideanSpace ℝ (Fin 4)) : equivalence p = (-p.1,translate p.2 p.1) := rfl

/-- The full five-dimensional transformation preserves Lebesgue measure exactly. -/
lemma measurePreserving_equivalence : MeasurePreserving equivalence := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).skew_product
    (μc := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) (μd := volume)
    (g := fun t (u : EuclideanSpace ℝ (Fin 4)) => translate u t) (by unfold translate; fun_prop) ?_
  · exact h
  · filter_upwards [] with t
    exact (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 4))) (t • direction)).map_eq

end DirichletWeylBound.PhaseIntegralShear
