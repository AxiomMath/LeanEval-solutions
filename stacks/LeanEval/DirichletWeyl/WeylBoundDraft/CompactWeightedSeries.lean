module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactWeightedSeries
open Complex MeasureTheory Set

/-- A fourth-power weight bound and linear coefficient bound leave a summable cubic decay. -/
lemma weighted_bound (a w : ℂ) {N Q C : ℝ} (hN : 1≤N) (hQ : 0<Q) (_hC : 0≤C)
    (ha : ‖a‖≤N) (hw : ‖w‖≤C*(N/Q)^(-4:ℝ)) :
    ‖a/(Real.sqrt N:ℂ)*w‖≤C*Q^4*N^(-3:ℝ) := by
  have hN0 : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hs : 1≤Real.sqrt N := (Real.one_le_sqrt).mpr hN
  have hc : ‖a/(Real.sqrt N:ℂ)‖≤N := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (norm_nonneg _) hs).trans ha
  calc
    _ ≤ N*(C*(N/Q)^(-4:ℝ)) := by
      rw [norm_mul]
      exact mul_le_mul hc hw (norm_nonneg _) hN0.le
    _ = _ := by
      rw [Real.rpow_neg (div_nonneg hN0.le hQ.le),Real.rpow_neg hN0.le]
      simp only [Real.rpow_ofNat]
      rw [div_pow]
      field_simp [hN0.ne',hQ.ne']

/-- Uniform compact domination gives summable absolute integrals against a continuous test. -/
lemma summable_integral_norm {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (M : ι → ℝ)
    (hM : Summable M) (_hMn : ∀i,0≤M i) (A B : ℝ)
    (hf : ∀i,ContinuousOn (f i) (Icc A B))
    (hb : ∀i t,t∈Icc A B → ‖f i t‖≤M i)
    (W : ℝ → ℂ) (hW : ContinuousOn W (Icc A B)) :
    Summable (fun i => ∫t in Icc A B, ‖W t*f i t‖) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  let D : ℝ := max C 0
  have hD : 0≤D := le_max_right _ _
  have hi (i : ι) : IntegrableOn (fun t => W t*f i t) (Icc A B) :=
    ContinuousOn.integrableOn_compact isCompact_Icc (hW.mul (hf i))
  apply Summable.of_nonneg_of_le (fun i => integral_nonneg (fun t => norm_nonneg _))
    (f := fun i => (volume.restrict (Icc A B)).real Set.univ*(D*M i))
  · intro i
    have hconst : Integrable (fun _ : ℝ => D*M i) (volume.restrict (Icc A B)) := integrable_const _
    calc
      _ ≤ ∫_t in Icc A B, D*M i := by
        apply integral_mono_ae (hi i).norm hconst
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [norm_mul]
        exact mul_le_mul ((hC t ht).trans (le_max_left _ _)) (hb i t ht) (norm_nonneg _) hD
      _ = _ := by rw [integral_const,smul_eq_mul]
  · exact (hM.mul_left D).mul_left _

/-- A genuine compact uniform majorant permits the full countable integral-sum interchange. -/
lemma hasSum_integral_mul {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ) (M : ι → ℝ)
    (hM : Summable M) (hMn : ∀i,0≤M i) (A B : ℝ)
    (hf : ∀i,ContinuousOn (f i) (Icc A B))
    (hb : ∀i t,t∈Icc A B → ‖f i t‖≤M i)
    (W : ℝ → ℂ) (hW : ContinuousOn W (Icc A B)) :
    HasSum (fun i => ∫t in Icc A B, W t*f i t)
      (∫t in Icc A B, ∑'i,W t*f i t) :=
  hasSum_integral_of_summable_integral_norm
    (fun i => ContinuousOn.integrableOn_compact isCompact_Icc (hW.mul (hf i)))
    (summable_integral_norm f M hM hMn A B hf hb W hW)

end DirichletWeylBound.CompactWeightedSeries
