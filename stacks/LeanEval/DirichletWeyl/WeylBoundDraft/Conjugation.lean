module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.NumberTheory.MulChar.Lemmas

set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Conjugation on the critical line

The conjugation identity is first proved for the Dirichlet series, then extended
from the half-plane of absolute convergence by the analytic identity theorem.
-/

open Complex Filter
open scoped Topology

local notation "conj" => starRingEnd ℂ

namespace DirichletCharacter

variable {q : ℕ}

theorem IsPrimitive.inv {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]

end DirichletCharacter

namespace DirichletWeylBound

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem LSeries_inv_eq_conj (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (χ⁻¹ ·) s = conj (LSeries (χ ·) (conj s)) := by
  rw [LSeries, LSeries, conj_tsum]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [LSeries.term, hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀]
    rw [show conj (χ n) = χ⁻¹ n from MulChar.star_apply' χ n]
    congr 1
    simpa using Complex.conj_cpow (n : ℂ) s (by simp [Real.pi_ne_zero.symm])

theorem LFunction_inv_eq_conj (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    χ⁻¹.LFunction s = conj (χ.LFunction (conj s)) := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hne : 2 ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (g := fun s ↦ conj (χ.LFunction (conj s))) ?_ ?_ hpc hne ?_ hs
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction _ _ (.inl hz)).differentiableWithinAt
  · refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) isOpen_compl_singleton
    change z ≠ 1 at hz
    have hzc : conj z ≠ 1 := by
      intro h
      apply hz
      simpa only [conj_conj, map_one] using congrArg conj h
    have hd := (DirichletCharacter.differentiableAt_LFunction χ (conj z) (.inl hzc)).conj_conj
    simpa [Function.comp_def] using hd.differentiableWithinAt (s := ({1}ᶜ : Set ℂ))
  · refine eventually_of_mem ?_ (fun z (hz : 1 < z.re) ↦ ?_)
    · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)
    · change χ⁻¹.LFunction z = conj (χ.LFunction (conj z))
      rw [DirichletCharacter.LFunction_eq_LSeries _ hz,
        DirichletCharacter.LFunction_eq_LSeries _ (by simpa using hz)]
      exact LSeries_inv_eq_conj χ z

theorem norm_LFunction_neg_height (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖χ.LFunction (1 / 2 + I * (-t))‖ = ‖χ⁻¹.LFunction (1 / 2 + I * t)‖ := by
  have hs : (1 / 2 + I * t : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [LFunction_inv_eq_conj χ hs, norm_conj]
  apply congrArg (fun z : ℂ ↦ ‖χ.LFunction z‖)
  norm_num [map_add, map_div₀, map_mul, map_ofNat]

end DirichletWeylBound
