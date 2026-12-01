/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/PuiseuxTail.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/
module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.Laurent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.RamifiedSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.BranchAnalytic

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Puiseux tail: tail bound assembly

The principal part of the Puiseux expansion (`laurentPoly`, `laurentI`, `laurentA`), the
convergent Laurent tail bound, real analyticity of real branches, and the assembly
`real_branch_full_holomorphic_continuation_of_sep` of the tail bound on complex spheres.
-/

open Filter Topology

namespace DorgeBauer

open Classical in
/-- Polynomial (integer-exponent) part of the Puiseux expansion of `H`, of order `n`. -/
noncomputable def laurentPoly (G : ℂ → ℂ) (e Kf n : ℕ) : Polynomial ℝ :=
  ∑ m ∈ ((Finset.range n).filter
      (fun k ↦ ∃ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) = (i : ℝ)) : Finset ℕ),
    Polynomial.C ((iteratedDeriv m G 0 / (Nat.factorial m : ℂ)).re) * Polynomial.X ^ ((Kf - m) / e)

open Classical in
/-- Finite set of genuinely non-natural Puiseux exponents of `H`, of order `n`. -/
noncomputable def laurentI (G : ℂ → ℂ) (e Kf n : ℕ) : Finset ℝ :=
  (((Finset.range n).filter
    (fun k ↦ iteratedDeriv k G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) ≠ (i : ℝ)) :
      Finset ℕ)).image (fun m : ℕ ↦ ((Kf : ℝ) - (m : ℝ)) / (e : ℝ))

open Classical in
/-- Coefficient function for the non-natural Puiseux part. -/
noncomputable def laurentA (G : ℂ → ℂ) (e Kf n : ℕ) : ℝ → ℝ :=
  fun σ ↦ ∑ m ∈ ((Finset.range n).filter
    (fun k ↦ (iteratedDeriv k G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) ≠ (i : ℝ))
      ∧ ((Kf : ℝ) - (k : ℝ)) / (e : ℝ) = σ) : Finset ℕ),
    (iteratedDeriv m G 0 / (Nat.factorial m : ℂ)).re

/-
**The principal part reassembles the order-`n` Puiseux partial sum.**

The integer-exponent polynomial part plus the non-natural fractional part together equal the
full order-`n` partial sum `∑_{m<n} c_m z^{(Kf-m)/e}`.
-/
lemma laurent_principal_eq (G : ℂ → ℂ) (e Kf n : ℕ) (he : 1 ≤ e) (z : ℂ) (_hz : z ≠ 0)
    (hreal : ∀ m, (iteratedDeriv m G 0).im = 0) :
    ((laurentPoly G e Kf n).map (algebraMap ℝ ℂ)).eval z
      + ∑ σ ∈ laurentI G e Kf n, (laurentA G e Kf n σ : ℂ) * z ^ (σ : ℂ)
      = ∑ m ∈ Finset.range n,
          (iteratedDeriv m G 0 / (m.factorial : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ) := by
  unfold laurentI laurentA laurentPoly
  rw [Finset.sum_image]
  · simp
    rw [Finset.sum_filter, Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    split_ifs <;> simp_all [Complex.ext_iff]
    · rcases ‹_› with ⟨i, hi⟩
      rw [div_eq_iff (by positivity)] at hi
      norm_cast at *
      simp_all
      rw [Int.subNatNat_eq_coe] at hi
      norm_num [show Kf - x = i * e from Nat.sub_eq_of_eq_add <| by linarith]
      norm_cast
      simp [Nat.mul_div_cancel _ he]
      norm_num [Rat.mkRat_eq_div, mul_div_cancel_right₀, show e ≠ 0 by linarith]
    · rw [Finset.sum_eq_single x] <;> simp_all [Complex.ext_iff]
      intro b hb hb' hb'' hb''' hb''''
      simp_all [div_eq_mul_inv]
  · intro m hm m' hm' h
    simp_all [div_eq_iff, ne_of_gt (zero_lt_one.trans_le he)]

/-
**Convergent Laurent expansion of the ramified branch, with uniform growth bounds.**

This is the second of the two deep analytic inputs behind `puiseux_tail_of_root_growth`.

Given the ramification data produced by `monodromy_ramification_index` — a single-valued
holomorphic function `F` on a punctured disk `{ w | 0 < ‖w‖ < ρ }` with a finite-order pole
bound `‖F w‖ ≤ Cf / ‖w‖ ^ Kf`, and the substitution relation `F (z⁻¹ ^ (1/e)) = H z` on the
tail spheres — the finite-order pole guarantees a **convergent** Laurent expansion
`F w = ∑_{n ≥ -Kf} cₙ wⁿ` on the punctured disk, converging with uniform bounds on circles.
Substituting `w = z⁻¹ ^ (1/e)` re-expresses this as a convergent Puiseux series for `H` in
fractional powers of `z`: the finitely many terms with `n < 0` split into the polynomial part
`poly` (exponents `-n/e ∈ ℕ`) and the genuinely fractional principal part `∑_{σ ∈ I} a σ · z^σ`
(exponents `-n/e ∉ ℕ`), while the terms with `n ≥ 0` sum to a tail bounded by `A · x^{s'}` on
the sphere `sphere x (x/2)`.  Non-polynomiality of `g` (`hnp`), transported through the
real-axis agreement `hagree`, forces the top exponent `s := max I` to be genuinely
*non-natural* (`s ∉ ℕ`; note `s` may be a negative integer) with a nonzero coefficient
`a s ≠ 0`. -/
lemma convergent_laurent_tail_bound
    (P : Polynomial (Polynomial ℤ)) (_hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hgana : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (_hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (_hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (e : ℕ) (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ) (Tr : ℝ)
    (he : 1 ≤ e) (hρ : 0 < ρ) (hCf : 0 ≤ Cf)
    (hTra : (2 * (T₀ : ℝ)) ≤ Tr) (hTrb : (2 : ℝ) ≤ Tr) (hTrT1 : T₁ ≤ Tr)
    (hFan : AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ})
    (hFgrow : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf)
    (hrel : ∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  obtain ⟨G, hGan, hFG⟩ := removable_pole_factor ρ Cf Kf F hρ hCf hFan hFgrow
  obtain ⟨m', hm'ne, hm'nn⟩ :
      ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) ∧
        ∀ m < m', ¬(iteratedDeriv m G 0 ≠ 0 ∧
          ∀ i : ℕ, ((Kf : ℝ) - (m : ℝ)) / (e : ℝ) ≠ (i : ℝ)) := by
    have h_exists_m' : ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧
        ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) := by
      have hT1T0 : (T₀ : ℝ) < T₁ := by
        rcases T₀ with ⟨_ | _ | T₀⟩ <;> norm_num at * <;> linarith
      apply DorgeBauer.laurent_nonnat_exp T₀ g ρ Kf F G hρ hg hgana hGan hFG hFan e he H T₁ Tr
        hTrb hTrT1 hT1T0 hagree hnp hrel
    obtain ⟨m', hm'⟩ :
        ∃ m' : ℕ, iteratedDeriv m' G 0 ≠ 0 ∧ ∀ i : ℕ, ((Kf : ℝ) - (m' : ℝ)) / (e : ℝ) ≠ (i : ℝ) ∧
          ∀ m < m', ¬(iteratedDeriv m G 0 ≠ 0 ∧
            ∀ i : ℕ, ((Kf : ℝ) - (m : ℝ)) / (e : ℝ) ≠ (i : ℝ)) := by
      have h_well_founded : WellFounded (fun m n : ℕ ↦ m < n) := wellFounded_lt
      have := h_well_founded.has_min
        { m | iteratedDeriv m G 0 ≠ 0 ∧ ∀ i : ℕ, (Kf - m : ℝ) / e ≠ i }
        ⟨h_exists_m'.choose, h_exists_m'.choose_spec⟩
      exact ⟨this.choose, this.choose_spec.1.1,
        fun i ↦ ⟨this.choose_spec.1.2 i, fun m hm ↦ fun h ↦ this.choose_spec.2 m h hm⟩⟩
    use m'
  obtain ⟨R, T, M, hTrT, hT2, hM, hexp⟩ :
      ∃ R : ℂ → ℂ, ∃ T : ℝ, ∃ M : ℝ, Tr ≤ T ∧ 2 ≤ T ∧ 0 ≤ M ∧
        ∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = (∑ m ∈ Finset.range (Kf + m' + 1),
                (iteratedDeriv m G 0 / (Nat.factorial m : ℂ)) * z ^ ((((Kf : ℝ) - m) / e : ℝ) : ℂ)) +
              z ^ ((((Kf : ℝ) - (Kf + m' + 1)) / e : ℝ) : ℂ) * R (z⁻¹ ^ ((e : ℂ)⁻¹)) ∧
            ‖R (z⁻¹ ^ ((e : ℂ)⁻¹))‖ ≤ M := by
    convert laurent_H_expansion_of_G ρ Kf F G hρ hGan hFG e he H Tr hTrb hrel (Kf + m' + 1) using 1
    norm_cast
  refine ⟨laurentPoly G e Kf (Kf + m' + 1), laurentI G e Kf (Kf + m' + 1),
    laurentA G e Kf (Kf + m' + 1), (Kf - m' : ℝ) / e, (Kf - (Kf + m' + 1) : ℝ) / e,
    2 ^ |(Kf - (Kf + m' + 1) : ℝ) / e| * M, T, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨m', ?_, ?_⟩ <;> norm_num [hm'ne, hm'nn]
  · intro σ hσ
    unfold laurentI at hσ
    obtain ⟨m, hm₁, rfl⟩ := Finset.mem_image.mp hσ
    simp_all [Finset.mem_filter, Finset.mem_range]
    obtain ⟨ha₁, ha₂, ha₃⟩ := hm₁
    gcongr
    exact le_of_not_gt fun h ↦ (hm'nn 0 |>.2 m h ha₂).elim fun x hx ↦ ha₃ x hx
  · exact fun i ↦ hm'nn i |>.1
  · unfold laurentA
    rw [Finset.sum_eq_single m'] <;> simp +contextual [hm'ne, hm'nn]
    · have hreal : ∀ m : ℕ, (iteratedDeriv m G 0).im = 0 :=
        laurent_coeff_real ρ Kf F G hρ hGan hFG e he H g T₁ Tr hTrb hTrT1 hagree hrel
      exact ⟨fun h ↦ hm'ne <| Complex.ext h <| hreal m', Nat.factorial_ne_zero _⟩
    · intro b hb₁ hb₂ hb₃ hb₄ hb₅
      specialize hm'nn b
      simp_all [div_eq_iff, ne_of_gt (zero_lt_one.trans_le he)]
  · have hss' : (Kf - (Kf + m' + 1) : ℝ) / e < (Kf - m' : ℝ) / e := by
      apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (e : ℝ))).2
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals linarith [show (e : ℝ) ≥ 1 by norm_cast, show (m' : ℝ) ≥ 0 by positivity, hss']
    · positivity
    · intro x hx z hz
      have hz_ne : z ≠ 0 := by
        rintro rfl
        norm_num at hz
        linarith [abs_of_nonneg (by linarith : 0 ≤ x)]
      have hreal : ∀ m, (iteratedDeriv m G 0).im = 0 :=
        laurent_coeff_real ρ Kf F G hρ hGan hFG e he H g T₁ Tr hTrb hTrT1 hagree hrel
      rw [hexp x hx z hz |>.1, sub_sub]
      rw [laurent_principal_eq G e Kf (Kf + m' + 1) he z hz_ne hreal]
      simp at *
      refine le_trans (mul_le_mul_of_nonneg_left (hexp x hx z hz |>.2) (by positivity)) ?_
      convert mul_le_mul_of_nonneg_right (laurent_tail_term_bound z x
        ((Kf - (Kf + m' + 1) : ℝ) / e) ((Kf - (Kf + m' + 1) : ℝ) / e)
        (by linarith) (mem_sphere_iff_norm.mpr hz) le_rfl) hM using 1
      · ring_nf
        norm_num [mul_comm]
      · ring

/-
**Real algebraic branches are real-analytic on the open ray.** -/
lemma real_branch_analytic
    (P : Polynomial (Polynomial ℤ)) (_hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)) := by
  contrapose! hroot
  contrapose! hg
  intro h_cont_diff
  have h_analytic : AnalyticOnNhd ℝ g (Set.Ioi (T₀ : ℝ)) := by
    intro x hx
    have := h_cont_diff x (Set.mem_Ici.mpr hx.out.le)
    exact (this.contDiffAt (Ici_mem_nhds hx)).analyticAt
  contradiction

/-- **Isolated Puiseux tail core (root + growth given form).**

This is the crisp irreducible analytic residual behind `sphere_bound_of_continuation`, with
the two provable groundwork facts supplied as explicit hypotheses:

* `hHroot` — `H` is a genuine root of the complex family on each tail ball (proved as
  `H_root_on_ball`);
* `hgrowth` — `H` has uniform polynomial growth on the tail spheres (proved as
  `H_poly_growth_on_spheres`). -/
lemma puiseux_tail_of_root_growth
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0)
    (C : ℝ) (N : ℕ) (hC : 0 ≤ C)
    (hgrowth : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  -- Step 1: monodromy over the annulus at infinity gives the ramification index `e` and a
  -- single-valued holomorphic function `F` on a punctured disk with a finite-order pole.
  obtain ⟨e, ρ, Cf, Kf, F, Tr, he, hρ, hCf, hTra, hTrb, hTrT1, hFan, hFgrow, hrel⟩ :=
    monodromy_ramification_index P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
      hHroot C N hC hgrowth
  -- Step 2: the finite-order pole yields a convergent Laurent/Puiseux expansion, and the
  -- uniform growth bounds give the tail estimate.
  exact convergent_laurent_tail_bound P hP_monic T₀ g hg
    (real_branch_analytic P hP_monic T₀ g hg hroot) hroot hnp T₁ H hT1a hT1b hcont hagree
    hHroot e ρ Cf Kf F Tr he hρ hCf hTra hTrb hTrT1 hFan hFgrow hrel

/-- **Deep Newton–Puiseux tail bound (continuation-given form).**

This is the isolated deep analytic core remaining behind
`DorgeBauer.real_branch_full_holomorphic_continuation`.  It takes the holomorphic
continuation `H` of the real branch `g` (already available, on the tail balls, from
`DorgeBauer.real_branch_holo_continuation_tail`) as *given* and asserts the existence of the
finite Puiseux principal part (`poly` for the non-negative integer exponents, `∑_{σ ∈ I} a σ
· z^σ` for the rest, top exponent `s := max I` non-natural with `a s ≠ 0`, rate `s' < s`)
together with the uniform tail bound `‖H − principal part‖ ≤ A · x^{s'}` on the complex
spheres `sphere x (x/2)` for real `x ≥ T`. -/
lemma sphere_bound_of_continuation
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧ T₁ ≤ T ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  -- `P` must have positive degree: a monic constant would have no roots, contradicting `hroot`.
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra h
    push_neg at h
    interval_cases hd : P.natDegree
    have hP1 : P = 1 := by
      have hlc : P.coeff 0 = 1 := by
        have hm := hP_monic
        rwa [Polynomial.Monic, Polynomial.leadingCoeff, hd] at hm
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
      rw [hC, hlc, map_one]
    have hev := hroot (T₀ : ℝ) le_rfl
    rw [hP1] at hev
    simp at hev
  -- Derive the two provable groundwork facts and apply the isolated Puiseux core.
  obtain ⟨C, N, hC, hgrowth⟩ :=
    H_poly_growth_on_spheres P hP_monic hP_deg T₀ g hroot T₁ H hT1a hT1b hcont hagree
  exact puiseux_tail_of_root_growth P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
    (fun x hx ↦ H_root_on_ball P T₀ g hroot T₁ H hT1a hT1b hcont hagree x hx) C N hC hgrowth

/-- **Assembled deep input under an explicit separability hypothesis.**

Under the extra hypothesis that the complex family `P.map (evalIntPolyComplex z)` is
separable for all `‖z‖ > B`, this proves the full conclusion of
`DorgeBauer.real_branch_full_holomorphic_continuation` by assembling:

* the holomorphic-continuation half `DorgeBauer.real_branch_holo_continuation_tail`
  (giving a single `H`, holomorphic up to the boundary on every right-half tail ball,
  agreeing with `g` on the real ray), and
* the isolated Newton–Puiseux tail bound `sphere_bound_of_continuation`. -/
theorem real_branch_full_holomorphic_continuation_of_sep
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ) (B : ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (hsep : ∀ z : ℂ, B < ‖z‖ → (P.map (evalIntPolyComplex z)).Separable) :
    ∃ (poly : Polynomial ℝ) (I : Finset ℝ) (a : ℝ → ℝ) (s s' A T : ℝ) (H : ℂ → ℂ),
      s ∈ I ∧ (∀ σ ∈ I, σ ≤ s) ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧ a s ≠ 0 ∧ s' < s ∧
      0 ≤ A ∧ (2 * (T₀ : ℝ)) ≤ T ∧ (2 : ℝ) ≤ T ∧
      (∀ x : ℝ, T ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2))) ∧
      (∀ y : ℝ, T / 2 ≤ y → H (y : ℂ) = (g y : ℂ)) ∧
      (∀ x : ℝ, T ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z - (poly.map (algebraMap ℝ ℂ)).eval z - ∑ σ ∈ I, (a σ : ℂ) * z ^ (σ : ℂ)‖
          ≤ A * x ^ s') := by
  obtain ⟨T₁, H, hT1a, hT1b, hcont, hagree⟩ :=
    real_branch_holo_continuation_tail P hP_monic T₀ g B hg.continuousOn hroot hsep
  obtain ⟨poly, I, a, s, s', A, T, hsI, hstop, hsnat, has, hss', hA, hTa, hTb, hTT1, hbound⟩ :=
    sphere_bound_of_continuation P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree
  refine ⟨poly, I, a, s, s', A, T, H, hsI, hstop, hsnat, has, hss', hA, hTa, hTb, ?_, ?_, hbound⟩
  · exact fun x hx ↦ hcont x (le_trans hTT1 hx)
  · exact fun y hy ↦ hagree y (le_trans (by linarith [hTT1] : T₁ / 2 ≤ T / 2) hy)

end DorgeBauer

end KLOS.HilbertQ

end
