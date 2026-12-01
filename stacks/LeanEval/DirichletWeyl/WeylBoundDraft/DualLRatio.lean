module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReciprocalL
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DualLRatio

open Complex MeasureTheory DualLProduct

noncomputable local instance {q : ℕ} : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _

/-- The exact analytic L-ratio in Annals (5.16), including the Euler factors removed at q. -/
noncomputable def ratio {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  product ψ s / (1 : DirichletCharacter ℂ q).LFunction (s 0+s 3)

theorem denominator_ne_zero {q : ℕ} [NeZero q] {s : Fin 4 → ℂ}
    (hs : 1 < (s 0+s 3).re) : (1 : DirichletCharacter ℂ q).LFunction (s 0+s 3) ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr (by
    intro h; rw [h] at hs; norm_num at hs)) hs.le

theorem differentiableAt_ratio {q : ℕ} [NeZero q] (ψ : Nonprincipal q) {s : Fin 4 → ℂ}
    (hs : 1 < (s 0+s 3).re) : DifferentiableAt ℂ (ratio ψ.val) s := by
  have hne : s 0+s 3 ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have he : DifferentiableAt ℂ (fun u : Fin 4 → ℂ => u 0+u 3) s := by fun_prop
  have hd := (DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) _ (.inl hne)).comp s
    he
  change DifferentiableAt ℂ (fun u : Fin 4 → ℂ => product ψ.val u / (1 : DirichletCharacter ℂ q).LFunction (u 0+u 3)) s
  have hi := (differentiableAt_inv (𝕜 := ℂ) (denominator_ne_zero hs)).comp s hd
  have hp : DifferentiableAt ℂ (product ψ.val) s := (differentiable_product ψ).differentiableAt
  simp only [div_eq_mul_inv]
  fun_prop

theorem norm_ratio_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℝ}
    (ha : 1/2 < a) (s : Fin 4 → ℂ) (hs : 2*a ≤ (s 0+s 3).re) :
    ‖ratio ψ s‖ ≤ rightLineMajorant (2*a) * ‖product ψ s‖ := by
  rw [ratio,div_eq_mul_inv,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ReciprocalL.norm_inv_LFunction_le (by linarith) 1 hs) (norm_nonneg _)

theorem continuous_ratio_slice {q : ℕ} [NeZero q] (ψ : Nonprincipal q)
    (σ v : Fin 4 → ℝ) (hσ : 1 < σ 0+σ 3) :
    Continuous (fun t : ℝ => ratio ψ.val (verticalSlice σ v t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (differentiableAt_ratio ψ ?_).continuousAt.comp
  · unfold verticalSlice; fun_prop
  · simpa [verticalSlice] using hσ

/-- The Möbius reciprocal bound preserves the exact four-factor moment strength. -/
theorem exists_ratio_moment_bound (a ε : ℝ) (ha : 1/2 < a) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (σ v : Fin 4 → ℝ), (∀ i, a ≤ σ i) →
      (∑ ψ : Nonprincipal q, ∫ t in -T..T, ‖ratio ψ.val (verticalSlice σ v t)‖) ≤
        C*((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε) := by
  classical
  obtain ⟨C,hC,hb⟩ := exists_product_moment_bound ε hε
  let B := rightLineMajorant (2*a)
  have hB : 0 ≤ B := rightLineMajorant_nonneg _
  refine ⟨(B+1)*C, mul_pos (by positivity) hC, ?_⟩
  intro q _ T hT σ v hσ
  have hσ' : 1 < σ 0+σ 3 := by linarith [hσ 0,hσ 3]
  have hh : (∑ ψ : Nonprincipal q, ∫ t in -T..T, ‖ratio ψ.val (verticalSlice σ v t)‖) ≤
      B * ∑ ψ : Nonprincipal q, ∫ t in -T..T, ‖product ψ.val (verticalSlice σ v t)‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ψ _
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((continuous_ratio_slice ψ σ v hσ').norm.intervalIntegrable _ _)
      ((intervalIntegrable_product ψ σ v _ _).const_mul B)
    intro t _
    exact norm_ratio_le ψ.val ha _ (by
      have hh : 2*a ≤ σ 0+σ 3 := by linarith [hσ 0,hσ 3]
      simpa [verticalSlice] using hh)
  calc
    _ ≤ B*(C*((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε)) :=
      hh.trans (mul_le_mul_of_nonneg_left (hb q T hT σ v (fun i => ha.le.trans (hσ i))) hB)
    _ ≤ (B+1)*(C*((q : ℝ)*(T+∑ i : Fin 4, |v i|))^(1+ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end DirichletWeylBound.DualLRatio
