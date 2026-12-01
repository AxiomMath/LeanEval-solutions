module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhInwardPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhOuterCutoff

/-- The exact outer remainder of the inward positive-v shell partition. -/
def weight (v : ℝ) : ℂ := 1-(DyadicPartition.cutoff (2*v):ℂ)

lemma smooth : ContDiff ℝ ∞ weight := by
  unfold weight DyadicPartition.cutoff
  exact contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

lemma zero {v : ℝ}(hv : v≤1/2) : weight v=0 := by
  rw [weight,DyadicPartition.cutoff_one (by linarith only [hv]),Complex.ofReal_one,sub_self]

lemma norm_le (v : ℝ) : ‖weight v‖≤1 := by
  have hlo := Real.smoothTransition.nonneg (x:=2-2*v)
  have hhi := Real.smoothTransition.le_one (x:=2-2*v)
  rw [weight,DyadicPartition.cutoff,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hhi])]
  linarith only [hlo]

lemma pointwise (N : ℕ){f : ℝ→ℂ}{Δ M : ℝ}(hΔ : 0<Δ)(hM : 0≤M)
    (hf : ∀v,‖f v‖≤M/(1+Δ*|v|)^(N+2))(v : ℝ) :
    ‖weight v*f v‖≤(M/(1+Δ/2)^N)*(1/(1+Δ*|v|)^2) := by
  by_cases hv : v≤1/2
  · rw [zero hv,zero_mul,norm_zero]
    positivity
  · have habs : 1/2≤|v| := (le_of_lt (lt_of_not_ge hv)).trans (le_abs_self v)
    rw [norm_mul]
    calc
      _ ≤ M/(1+Δ*|v|)^(N+2) := (mul_le_of_le_one_left (norm_nonneg _) (norm_le v)).trans (hf v)
      _ = M/((1+Δ*|v|)^N*(1+Δ*|v|)^2) := by rw [pow_add]
      _ ≤ M/((1+Δ/2)^N*(1+Δ*|v|)^2) := by
        apply div_le_div_of_nonneg_left hM (by positivity)
        gcongr
        nlinarith only [habs,hΔ]
      _ = _ := by rw [div_mul_eq_div_div];ring

/-- The literal outer cutoff gains arbitrary powers of Delta without changing original R. -/
theorem exists_bound (N : ℕ) : ∃C : ℝ,0<C ∧ ∀f : ℝ→ℂ,∀Δ M : ℝ,0<Δ → 0≤M →
    (∀v,‖f v‖≤M/(1+Δ*|v|)^(N+2)) →
    ‖∫v : ℝ,weight v*f v‖≤C*M/Δ/(1+Δ/2)^N := by
  let C := |∫u : ℝ,ShortSmallTail.kernel u|+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro f Δ M hΔ hM hf
  calc
    _ ≤ ∫v : ℝ,(M/(1+Δ/2)^N)*(1/(1+Δ*|v|)^2) :=
      norm_integral_le_of_norm_le ((ShortSmallTail.integrable_scaled_kernel hΔ).const_mul _)
        (Filter.Eventually.of_forall (pointwise N hΔ hM hf))
    _ = (M/(1+Δ/2)^N)*((∫u : ℝ,ShortSmallTail.kernel u)/Δ) := by
      rw [integral_const_mul,ShortSmallTail.integral_scaled_kernel hΔ]
    _ ≤ (M/(1+Δ/2)^N)*(C/Δ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hΔ.le
      exact (le_abs_self _).trans (by dsimp [C];linarith)
    _ = _ := by ring

end DirichletWeylBound.SinhOuterCutoff
