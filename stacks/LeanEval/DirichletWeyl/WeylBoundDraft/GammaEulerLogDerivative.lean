module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GammaEulerDerivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace DirichletWeylBound.GammaEulerMellin

lemma add_nat_ne_zero {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z + m ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hr
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma logDeriv_GammaSeq {N : ℕ} (hN : N ≠ 0) {z : ℂ} (hz : 0 < z.re) :
    logDeriv (fun w => GammaSeq w N) z =
      Complex.log (N : ℂ) - ∑ m ∈ Finset.range (N+1), (z + m)⁻¹ := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
  have hp : ∏ m ∈ Finset.range (N+1), (z+m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun m _ => add_nat_ne_zero hz m)
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (N : ℂ)^w) z :=
    differentiableAt_id.const_cpow (Or.inl hNc)
  unfold GammaSeq
  rw [logDeriv_fun_div (f := fun w : ℂ => (N : ℂ)^w * N.factorial)
    (g := fun w : ℂ => ∏ m ∈ Finset.range (N+1), (w+m)) z (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hNc)) hfac) hp
    (hpow.mul_const _) (by fun_prop), logDeriv_mul_const z _ hfac]
  rw [logDeriv_fun_prod (fun m _ => add_nat_ne_zero hz m) (fun _ _ => by fun_prop)]
  congr 1
  · simp only [logDeriv_apply]
    have hd := Complex.deriv_const_cpow (f := fun w : ℂ => w) (x := z) differentiableAt_id (N : ℂ)
    change deriv (fun w : ℂ => (N : ℂ) ^ w) z / _ = _
    rw [hd]
    simp only [deriv_id'', mul_one]
    exact mul_div_cancel_right₀ _ (cpow_ne_zero_iff.mpr (Or.inl hNc))
  · apply Finset.sum_congr rfl
    intro m hm
    simp [logDeriv_apply]

lemma tendsto_logDeriv_GammaSeq {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => logDeriv (fun w => GammaSeq w (N+1)) z)
      atTop (𝓝 (digamma z)) := by
  unfold digamma
  simp only [logDeriv_apply]
  exact (tendsto_deriv_GammaSeq hz).div
    ((GammaSeq_tendsto_Gamma z).comp (tendsto_add_atTop_nat 1)) (Gamma_ne_zero_of_re_pos hz)

lemma tendsto_digamma_difference {z u : ℂ} (hz : 0 < z.re) (hzu : 0 < (z+u).re) :
    Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N+2), u / ((z+m)*(z+u+m)))
      atTop (𝓝 (digamma (z+u) - digamma z)) := by
  have h := (tendsto_logDeriv_GammaSeq hzu).sub (tendsto_logDeriv_GammaSeq hz)
  apply h.congr'
  filter_upwards with N
  rw [logDeriv_GammaSeq (Nat.succ_ne_zero N) hzu, logDeriv_GammaSeq (Nat.succ_ne_zero N) hz]
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  field_simp [add_nat_ne_zero hz m, add_nat_ne_zero hzu m]
  ring

end DirichletWeylBound.GammaEulerMellin
