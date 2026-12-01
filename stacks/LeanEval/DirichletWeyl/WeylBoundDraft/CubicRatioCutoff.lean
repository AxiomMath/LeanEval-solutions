module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubicPhaseMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactJetBounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CubicRatioCutoff
open Complex Real Set ProductMellin
open scoped ContDiff

/-- Uniform positive lower and upper bounds for the cubic ratio on a fixed positive box. -/
theorem ratio_bounds (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i)
    {x : Space 4} (hx : x ∈ box a b) :
    a 0*a 1*a 2/b 3 ≤ CubicPhaseMellin.ratio x ∧
      CubicPhaseMellin.ratio x ≤ b 0*b 1*b 2/a 3 := by
  have hxp (i : Fin 4) : 0 < x i := (ha i).trans_le (hx i).1
  have hbp (i : Fin 4) : 0 < b i := (ha i).trans_le (hab i)
  dsimp [CubicPhaseMellin.ratio]
  constructor
  · apply div_le_div₀ (mul_pos (mul_pos (hxp 0) (hxp 1)) (hxp 2)).le _ (hxp 3) (hx 3).2
    exact mul_le_mul (mul_le_mul (hx 0).1 (hx 1).1 (ha 1).le (hxp 0).le)
      (hx 2).1 (ha 2).le (mul_pos (hxp 0) (hxp 1)).le
  · apply div_le_div₀ (mul_pos (mul_pos (hbp 0) (hbp 1)) (hbp 2)).le _ (ha 3) (hx 3).1
    exact mul_le_mul (mul_le_mul (hx 0).2 (hx 1).2 (hxp 1).le (hbp 0).le)
      (hx 2).2 (hxp 2).le (mul_pos (hbp 0) (hbp 1)).le

/-- A genuine smooth cutoff on a positive interval, equal to one on [m,M]. -/
theorem exists_interval_cutoff {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ η : ℝ → ℂ, ContDiff ℝ ∞ η ∧ Function.support η ⊆ Icc (m/4) (2*M) ∧
      ∀ y ∈ Icc m M, η y = 1 := by
  let φ : ContDiffBump M := ⟨M-m/2,M-m/4,by linarith,by linarith⟩
  refine ⟨fun y => (φ y : ℂ),Complex.ofRealCLM.contDiff.comp φ.contDiff,?_,?_⟩
  · intro y hy
    have hy' : φ y ≠ 0 := by simpa using hy
    have h : y ∈ Function.support φ := hy'
    rw [φ.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at h
    constructor <;> dsimp [φ] at h <;> linarith
  · intro y hy
    have h : φ y = 1 := φ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> dsimp [φ] <;> linarith [hy.1,hy.2])
    simp [h]

/-- The cutoff and all its derivative constants are chosen once from the support box,
before every conductor, profile and dilation. -/
theorem exists_cutoff (a b : Fin 4 → ℝ) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    ∃ (u₀ u₁ : ℝ) (η : ℝ → ℂ) (E : ℝ), u₀ < u₁ ∧ 0 < E ∧
      ContDiff ℝ ∞ η ∧ Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) ∧
      (∀ x ∈ box a b, η (CubicPhaseMellin.ratio x) = 1) ∧
      ∀ j ≤ 5, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (fun u => η (Real.exp u)) u‖ ≤ E := by
  let m := a 0*a 1*a 2/b 3
  let M := b 0*b 1*b 2/a 3
  have hbp (i : Fin 4) := (ha i).trans_le (hab i)
  have hm : 0 < m := div_pos (mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)) (hbp 3)
  have hx : WithLp.toLp 2 a ∈ box a b := fun i => ⟨le_rfl,hab i⟩
  have hr := ratio_bounds a b ha hab hx
  have hmM : m ≤ M := hr.1.trans hr.2
  have hM : 0 < M := hm.trans_le hmM
  obtain ⟨η,hη,hs,hηone⟩ := exists_interval_cutoff hm hmM
  let u₀ := Real.log (m/4)
  let u₁ := Real.log (2*M)
  have hu : u₀ < u₁ := Real.log_lt_log (by positivity) (by linarith)
  have he0 : Real.exp u₀ = m/4 := Real.exp_log (by positivity)
  have he1 : Real.exp u₁ = 2*M := Real.exp_log (by positivity)
  have hf : ContDiff ℝ ∞ (fun u => η (Real.exp u)) := hη.comp Real.contDiff_exp
  obtain ⟨E,hE,hbnd⟩ := CompactJetBounds.exists_jet_bound hf (isCompact_Icc (a := u₀) (b := u₁)) 5
  refine ⟨u₀,u₁,η,E,hu,by linarith,hη,?_,?_,?_⟩
  · simpa only [he0,he1] using hs
  · intro x hx
    exact hηone _ (ratio_bounds a b ha hab hx)
  · intro j hj u hu
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbnd j hj u hu

end DirichletWeylBound.CubicRatioCutoff
