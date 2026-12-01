/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), part of file InverseGalois/Hilbert/Analytic/DorgeBauerPuiseux.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: Newton–Puiseux data of real branches

The deep Newton–Puiseux inputs (branch continuation, holomorphic representation, remainder bound, principal part, leading derivative asymptotics) for real branches of a monic polynomial over `ℤ[T]`. -/

open _root_.Polynomial ResolventConstruction

section PuiseuxDataComputation
open Filter Topology

/-- **Deep Newton–Puiseux input (branch-continuation form).** -/
lemma real_branch_full_holomorphic_continuation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (H : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  -- `P` has positive `Y`-degree: otherwise `P = C 1`, whose specialization has no root,
  -- contradicting `hroot`.
  have hP_deg : 1 ≤ P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
    · exfalso
      have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : P.coeff 0 = 1 := by
        have h : P.leadingCoeff = 1 := hP_monic
        rwa [Polynomial.leadingCoeff, h0] at h
      have hr := hroot (T₀ : ℝ) le_rfl
      rw [hPC, hc0] at hr
      simp [evalIntPolyReal] at hr
    · exact hpos
  -- Separable radical reduction of the family over `ℂ`.
  obtain ⟨Q, B, hQmonic, hQdvd, hB, hQsep, hQsame⟩ :=
    ComplexSeparableReduction.exists_complex_separable_reduction P hP_monic hP_deg
  -- `g` is also a branch root of `Q`, since `Q` and `P` share complex specialisation roots.
  have hrootQ : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (Q.map (evalIntPolyReal x)).eval (g x) = 0 := by
    intro x hx
    have hPc : (P.map (evalIntPolyComplex (x : ℂ))).eval ((g x : ℂ)) = 0 := by
      rw [evalIntPolyComplex_ofReal, hroot x hx]
      norm_num
    have hQc : (Q.map (evalIntPolyComplex (x : ℂ))).eval ((g x : ℂ)) = 0 :=
      (hQsame (x : ℂ) ((g x : ℂ))).mpr hPc
    rw [evalIntPolyComplex_ofReal] at hQc
    exact_mod_cast hQc

  -- and the Newton–Puiseux tail bound (`sphere_bound_of_continuation`) in `PuiseuxTail`.
  exact DorgeBauer.real_branch_full_holomorphic_continuation_of_sep
    Q hQmonic T₀ g B hg hrootQ hnp hQsep

/-- **Deep Newton–Puiseux input (holomorphic-representation form).**

This is the single genuinely deep analytic input.  It packages the convergent Newton–Puiseux
/ Staudt expansion of the real algebraic branch `g` at infinity together with its complex
holomorphic continuation.  For a smooth non-polynomial real branch `g` of the monic family
`P(x, ·)` on a tail `[T₀, ∞)`, it asserts the existence of: -/
lemma real_branch_holomorphic_puiseux_representation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (G : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ G (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y →
        G (y : ℂ) = ((g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ : ℝ) : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2), ‖G z‖ ≤ A * x ^ s') := by
  -- Take the deep branch continuation `H` and subtract the explicit principal part.
  obtain ⟨poly, I, a, s, s', A, T, H, hsI, hstop, hsnat, has, hss', hA, hT0, hT2,
      hHdc, hHag, hHb⟩ :=
    real_branch_full_holomorphic_continuation P hP_monic T₀ g hg hroot hnp
  refine ⟨poly, I, a, s, s', A, T,
    (fun z ↦ H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)),
    hsI, hstop, hsnat, has, hss', hA, hT0, hT2, ?_, ?_, ?_⟩
  · -- Holomorphy of the remainder: `H` minus the (holomorphic) principal part.
    intro x hx
    have h1 := hHdc x hx
    have h2 := puiseux_principal_part_diffContOnCl x (le_trans hT2 hx)
      (poly.map (algebraMap ℝ ℂ)) I (fun σ ↦ (a σ : ℂ))
    convert h1.sub h2 using 1
    funext z
    simp [sub_sub]
  · -- Agreement with the real remainder on the real axis (`cpow = rpow` for `y > 0`).
    intro y hy
    have hypos : (0 : ℝ) ≤ y := by linarith [hT2, hy]
    show H (y : ℂ) - (poly.map (algebraMap ℝ ℂ)).eval (y : ℂ)
        - ∑ σ ∈ I, (a σ : ℂ) * (y : ℂ) ^ (σ : ℂ)
      = ((g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ : ℝ) : ℂ)
    rw [hHag y hy]
    have hpe : (poly.map (algebraMap ℝ ℂ)).eval (y : ℂ) = ((poly.eval y : ℝ) : ℂ) := by
      rw [Polynomial.eval_map, show (y : ℂ) = algebraMap ℝ ℂ y from rfl,
        Polynomial.eval₂_at_apply]
      simp
    rw [hpe]
    have hcpow : ∀ σ : ℝ, (a σ : ℂ) * (y : ℂ) ^ (σ : ℂ) = (((a σ) * y ^ σ : ℝ) : ℂ) := by
      intro σ
      rw [Complex.ofReal_mul, Complex.ofReal_cpow hypos]
    rw [Finset.sum_congr rfl (fun σ _ ↦ hcpow σ)]
    push_cast
    ring
  · -- The sphere bound is exactly the deep input's bound.
    intro x hx z hz
    exact hHb x hx z hz

/- -/
lemma real_root_branch_puiseux_remainder_bound
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      ∃ T : ℝ, ∀ m : ℕ, ∃ C : ℝ, ∀ x : ℝ, T ≤ x →
        |iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x|
          ≤ C * x ^ (s' - (m : ℝ)) := by
  obtain ⟨poly, I, a, s, s', A, T, G, hsI, hstop, hsnat, has, hss', hA, hT1, hT2, hDC,
      hagree, hbound⟩ :=
    real_branch_holomorphic_puiseux_representation P hP_monic T₀ g hg hroot hnp
  use poly, I, a, s, s', hsI, hstop, hsnat, has, hss'
  use T
  intro m
  use (m.factorial : ℝ) * A * 2 ^ m
  intro x hx
  have h_cont_diff : ContDiffOn ℝ ⊤ (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ)
      (Set.Ioo (x - x / 2) (x + x / 2)) := by
    refine ContDiffOn.sub (ContDiffOn.sub (hg.mono ?_) ?_) ?_
    · intro y hy
      have hT2' : (T₀ : ℝ) ≤ T / 2 := by linarith
      show (T₀ : ℝ) ≤ y
      linarith [hy.1, hy.2, hT2']
    · apply ContDiff.contDiffOn
      simp only [Polynomial.eval_eq_sum_range]
      fun_prop
    · apply ContDiffOn.sum
      intro σ hσ
      apply ContDiffOn.mul
      · exact contDiffOn_const
      · exact ContDiffOn.rpow contDiffOn_id contDiffOn_const <| by
          intro y hy
          exact ne_of_gt <| by linarith [hy.1, hy.2]
  have := abs_iteratedDeriv_le_of_holo_extension
    (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) G x (x / 2) (A * x ^ s') m
    (by linarith) (hDC x hx) h_cont_diff (fun y hy ↦ hagree y (by linarith [hy.1, hy.2]))
    (fun z hz ↦ hbound x hx z hz)
  convert this using 1
  norm_num [Real.rpow_sub (by linarith : 0 < x)]
  ring_nf
  norm_num

/-- **Deep Newton–Puiseux input (principal-part form).**  The `Tendsto … 0` remainder form of
the finite Puiseux principal part; it is now *proved* from the explicit-rate deep input
`real_root_branch_puiseux_remainder_bound` by an elementary squeeze (`s' − s < 0`).  For a
smooth non-polynomial real branch `g` of the monic family `P(x, ·)` on a tail, there is a
polynomial part `poly` and a finite non-integer Puiseux part `F = ∑_{σ ∈ I} a σ · x^σ` with
non-natural top exponent `s := max I` and nonzero leading coefficient `a s ≠ 0`, whose
remainder `g − poly − F` decays faster than the leading term in every derivative order. -/
lemma real_root_branch_puiseux_principal_part
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧
      ∀ m : ℕ, Filter.Tendsto
        (fun x ↦ iteratedDeriv m
            (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x / x ^ (s - (m : ℝ)))
        Filter.atTop (nhds 0) := by
  -- Deep input in explicit-rate form: the remainder derivatives are bounded by `x^{s'-m}`
  -- with `s' < s`.  The `Tendsto … 0` conclusion is then an elementary squeeze.
  obtain ⟨poly, I, a, s, s', hsI, hstop, hsnat, has, hss', T, hbound⟩ :=
    real_root_branch_puiseux_remainder_bound P hP_monic T₀ g hg hroot hnp
  refine ⟨poly, I, a, s, hsI, hstop, hsnat, has, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound m
  -- Squeeze: `|R⁽ᵐ⁾(x) / x^{s-m}| ≤ C · x^{s'-s}` on the tail, and `C · x^{s'-s} → 0`.
  apply squeeze_zero_norm' (a := fun x ↦ C * x ^ (s' - s))
  · filter_upwards [eventually_ge_atTop (max T 1)] with x hxm
    have hx : T ≤ x := le_trans (le_max_left _ _) hxm
    have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hxm
    have hx0 : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx1
    have hxpow : (0 : ℝ) < x ^ (s - (m : ℝ)) := Real.rpow_pos_of_pos hx0 _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hxpow, div_le_iff₀ hxpow]
    calc |iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x|
          ≤ C * x ^ (s' - (m : ℝ)) := hC x hx
      _ = C * x ^ (s' - s) * x ^ (s - (m : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_add hx0,
              show s' - s + (s - (m : ℝ)) = s' - (m : ℝ) by ring]
  · have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (s' - s)) Filter.atTop (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := s - s') (by linarith)
      simpa [neg_sub] using this
    simpa using h0.const_mul C

/-- **Deep Newton–Puiseux input: leading derivative asymptotic of a non-polynomial real
algebraic branch.**

This isolates the single genuinely analytic input behind `real_root_branch_classify`.  If a
smooth real branch `g` of the monic family `P(x, ·)` on a tail `[T₀, ∞)` is *not* eventually
equal to a real polynomial, then it carries a Newton–Puiseux leading derivative asymptotic
`g⁽ᵐ⁾(x) ∼ c · (descPochhammer ℝ m).eval s · x^{s−m}` for all high `m`, with a nonzero
coefficient `c ≠ 0` and a non-natural exponent `s ∉ ℕ`. -/
lemma real_root_branch_puiseux_data
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) :
    ∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m g x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m))) := by
  -- Deep input: the polynomial part `poly` and the finite non-integer Puiseux part
  -- `F = ∑ a σ x^σ` (top exponent `s`, non-natural, nonzero coefficient).
  obtain ⟨poly, I, a, s, hsI, hstop, hsnat, has, hrem⟩ :=
    real_root_branch_puiseux_principal_part P hP_monic T₀ g hg hroot hnp
  -- Beyond the degree of the polynomial part, `poly` no longer contributes to the
  -- derivative, so the leading behaviour is governed by the non-integer part.
  refine ⟨s, a s, poly.natDegree + 1, has, hsnat, fun m hm ↦ ?_⟩
  -- Combine the remainder decay with the leading-term computation.
  have hadd := (hrem m).add (finite_puiseux_deriv_asymptotic I a s hsI hstop m)
  rw [zero_add] at hadd
  apply hadd.congr'
  filter_upwards [eventually_gt_atTop (max (T₀ : ℝ) 0)] with x hx
  simp only [max_lt_iff] at hx
  obtain ⟨hxT, hx0⟩ := hx
  have hgat : ContDiffAt ℝ (m:ℕ) g x := (hg.contDiffAt (Ici_mem_nhds hxT)).of_le le_top
  have hFat : ContDiffAt ℝ (m:ℕ) (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x := by
    apply ContDiffAt.sum
    intro σ hσ
    have : ContDiffAt ℝ (m:ℕ∞) (fun y : ℝ ↦ y ^ σ) x :=
      Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx0)
    refine contDiffAt_const.mul ?_
    exact_mod_cast this
  have hPat : ContDiffAt ℝ (m:ℕ) (fun y ↦ poly.eval y) x := by
    have heq : (fun y : ℝ ↦ (aeval y) poly) = (fun y ↦ poly.eval y) := by
      funext y
      simp [Polynomial.aeval_def, Polynomial.eval₂_id]
    rw [← heq]
    exact (contDiff_aeval (𝕜 := ℝ) poly (n := (⊤ : WithTop ℕ∞))).contDiffAt.of_le le_top
  -- The polynomial part vanishes in the `m`-th derivative once `m > deg poly`.
  have hqzero : iteratedDeriv m (fun y ↦ poly.eval y) x = 0 :=
    iteratedDeriv_polynomial_eval_zero poly m (by omega) x
  have hsub : ContDiffAt ℝ (m:ℕ) (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x :=
    (hgat.sub hPat).sub hFat
  have hfeq : ((fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ)
      + (fun y ↦ poly.eval y) + fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) = g := by
    funext y
    simp only [Pi.add_apply]
    ring
  have h12cd : ContDiffAt ℝ (m:ℕ)
      ((fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) + fun y ↦ poly.eval y) x :=
    hsub.add hPat
  have key : iteratedDeriv m g x
      = iteratedDeriv m (fun y ↦ g y - poly.eval y - ∑ σ ∈ I, a σ * y ^ σ) x
        + iteratedDeriv m (fun y ↦ poly.eval y) x
        + iteratedDeriv m (fun y ↦ ∑ σ ∈ I, a σ * y ^ σ) x := by
    conv_lhs => rw [← hfeq]
    rw [iteratedDeriv_add h12cd hFat, iteratedDeriv_add hsub hPat]
  rw [key, hqzero]
  ring

end PuiseuxDataComputation

end KLOS.HilbertQ

end
