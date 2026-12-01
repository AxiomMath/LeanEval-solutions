module
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EvenCoshProductL1
open MeasureTheory Set

/-- Away from the origin, the original cosh weight is controlled by the KL sinh weight. -/
lemma cosh_le_two_sinh {t : ℝ} (ht : 1≤t) : Real.cosh (Real.pi*t)≤2*Real.sinh (Real.pi*t) := by
  have hp : 1≤Real.pi*t := by nlinarith [Real.two_le_pi]
  have hs := Real.self_le_sinh_iff.mpr (by linarith : 0≤Real.pi*t)
  have he := Real.exp_le_one_iff.mpr (by linarith : -(Real.pi*t)≤0)
  have hc : Real.cosh (Real.pi*t)=Real.sinh (Real.pi*t)+Real.exp (-(Real.pi*t)) := by
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  linarith

/-- A continuous even function integrable on the positive axis is integrable on the whole line. -/
lemma integrable_even {f : ℝ → ℝ} (he : ∀t,f (-t)=f t) (hi : IntegrableOn f (Ioi 0)) :
    Integrable f := by
  have hp : IntegrableOn f (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
  have hn := (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
    (Homeomorph.neg ℝ).measurableEmbedding).2 hp
  have hm : IntegrableOn f (Iic 0) := by
    simpa [Function.comp_def,he] using hn
  simpa only [Iic_union_Ici,integrableOn_univ] using hm.union hp

/-- Two genuine KL-square integrability bounds give absolute convergence with the full cosh weight. -/
theorem integrable (F G : ℝ → ℂ) (hF : Continuous F) (hG : Continuous G)
    (hFe : ∀t,F (-t)=F t) (hGe : ∀t,G (-t)=G t)
    (hFi : IntegrableOn (fun t => t*Real.sinh (Real.pi*t)*‖F t‖^2) (Ioi 0))
    (hGi : IntegrableOn (fun t => t*Real.sinh (Real.pi*t)*‖G t‖^2) (Ioi 0)) :
    Integrable (fun t => |t| *Real.cosh (Real.pi*t)*‖F t‖*‖G t‖) := by
  let f : ℝ → ℝ := fun t => |t| *Real.cosh (Real.pi*t)*‖F t‖*‖G t‖
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have hb : IntegrableOn f (Icc 0 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have ht : IntegrableOn f (Ioi 1) := by
    have hi0 : IntegrableOn (fun t => 2*(t*Real.sinh (Real.pi*t)*‖F t‖^2+
        t*Real.sinh (Real.pi*t)*‖G t‖^2)) (Ioi 0) := (hFi.add hGi).const_mul 2
    have hi := hi0.mono_set (show Ioi (1:ℝ)⊆Ioi 0 by intro t ht; exact lt_trans zero_lt_one (show (1:ℝ)<t from ht))
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := lt_trans zero_lt_one (show (1:ℝ)<t from ht)
    have hs : 0≤t*Real.sinh (Real.pi*t) := mul_nonneg ht0.le (Real.sinh_nonneg_iff.mpr (by positivity))
    have hab : ‖F t‖*‖G t‖≤‖F t‖^2+‖G t‖^2 := by nlinarith [sq_nonneg (‖F t‖-‖G t‖)]
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f t by dsimp [f]; positivity)]
    dsimp only [f]
    rw [abs_of_pos ht0]
    calc
      _ ≤ t*(2*Real.sinh (Real.pi*t))*‖F t‖*‖G t‖ := by gcongr; exact cosh_le_two_sinh ht.le
      _ ≤ 2*(t*Real.sinh (Real.pi*t))*(‖F t‖^2+‖G t‖^2) := by
        nlinarith [mul_le_mul_of_nonneg_left hab (mul_nonneg (by norm_num : (0:ℝ)≤2) hs)]
      _ = _ := by ring
  apply integrable_even (f:=f) (fun t => by simp only [f,abs_neg,mul_neg,Real.cosh_neg,hFe,hGe])
  exact (hb.union ht).mono_set (by intro t ht; by_cases h:t≤1; exact Or.inl ⟨ht.le,h⟩; exact Or.inr (lt_of_not_ge h))

end DirichletWeylBound.EvenCoshProductL1
