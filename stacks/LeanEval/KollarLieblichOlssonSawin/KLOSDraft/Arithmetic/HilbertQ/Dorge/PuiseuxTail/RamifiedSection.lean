/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/PuiseuxTail.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/
module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.Growth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.ComplexSeparableReduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.RamifiedSection

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Puiseux tail: ramified single-valued root sections

Single-valued root sections over the punctured disk at infinity (`separable_ramified_root_section`,
`ramified_root_section`), the pole bound for such roots (`root_pole_bound`) and the
monodromy ramification index (`monodromy_ramification_index`).
-/

open Filter Topology

namespace DorgeBauer

/-
**Ramified single-valued root section on a punctured disk (monodromy core).**

This is the *deep* content of `monodromy_ramification_index`, isolated so that the
finite-order pole bound becomes provable glue (see `root_pole_bound`).

The holomorphic branch `H` is defined and single-valued only on the tail balls
`ball x (x/2)` strung along the positive real axis; it is a root of the algebraic family
`P.map (evalIntPolyComplex z)`.  Continuing `H` around the (non-simply-connected) annulus
at infinity `{ z | R < ‖z‖ }` permutes the finitely many root branches, and the monodromy
of the generator of `π₁ ≃ ℤ` is a permutation of finite order `e` (the *ramification
index*).  Trivializing this monodromy via the `e`-fold covering `w ↦ w⁻ᵉ` yields a genuinely
**single-valued** holomorphic function `F` on a punctured disk `{ w | 0 < ‖w‖ < ρ }` around
the origin.  Two facts are recorded here:

* `F` is a genuine root of the specialised family at `z = (w⁻¹) ^ e` (the covering-space
  relation, pulled back through `w ↦ w⁻ᵉ`);
* on the tail spheres `F (z⁻¹ ^ (1/e)) = H z` (the substitution relation).

**Ramified single-valued root section over a *separable* covering (pure monodromy core).**

With separability supplied as a hypothesis — so `DorgeBauer.rootProj` is a genuine covering
map over the annulus at infinity `{ z | B < ‖z‖ }` (`DorgeBauer.rootProj_isCoveringMapOn`) —
this is the pure fundamental-group / covering-space content of `ramified_root_section`,
stripped of the algebraic squarefree reduction (which is now
`ComplexSeparableReduction.exists_complex_separable_reduction`, a proved lemma). -/
lemma separable_ramified_root_section
    (Q : Polynomial (Polynomial ℤ)) (hQ_monic : Q.Monic) (B : ℝ) (hB : 1 ≤ B)
    (hQsep : ∀ z : ℂ, B < ‖z‖ → (Q.map (evalIntPolyComplex z)).Separable)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1B : 2 * B < T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (Q.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (e : ℕ) (ρ : ℝ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧ B < Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
          (Q.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by
  --This follows from the fact that the branch `H` matches `g` on the positive real axis and `g` is periodic with period `2 * Real.pi * Complex.I * e`.
  obtain ⟨e, g, he, hg⟩ := DorgeBauer.exists_periodic_exp_lift Q hQ_monic B hB hQsep (Complex.log (T₁ : ℂ)) (by
    rw [Complex.log_re]
    norm_num
    exact Real.log_lt_log (by linarith) (by linarith)) (H (T₁ : ℂ)) (by
    convert hHroot T₁ le_rfl (T₁ : ℂ) _ using 1 <;> norm_num [Complex.exp_log, show T₁ ≠ 0 by linarith]
    linarith)
  refine ⟨e, Real.exp (- (Real.log B) / e), fun w ↦ g (- (e : ℂ) * Complex.log w), T₁, he, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · linarith
  · linarith
  · -- Apply `root_comp_holomorphic` with the given conditions.
    have hφ : DifferentiableOn ℂ (fun w ↦ (w⁻¹) ^ e)
        {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-(Real.log B) / e)} :=
      DifferentiableOn.pow (differentiableOn_id.inv fun w hw ↦ by
        simp_all only [Metric.mem_ball, norm_pos_iff, ne_eq, Set.mem_setOf_eq, id_eq,
          not_false_eq_true]) _
    have hF : ContinuousOn (fun w ↦ g (-(e : ℂ) * Complex.log w))
        {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-(Real.log B) / e)} :=
      DorgeBauer.periodic_log_comp_continuous g B hB e he hg.1 hg.2.2.2
    have hroot : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < Real.exp (-(Real.log B) / e) →
        (Q.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (g (-(e : ℂ) * Complex.log w)) = 0 := by
      intros w hw_pos hw_lt
      have h_exp : Complex.exp (-(e : ℂ) * Complex.log w) = (w⁻¹) ^ e := by
        have := Complex.exp_int_mul (-Complex.log w) e
        simp_all [Complex.exp_neg, Complex.exp_log]
      rw [← h_exp, hg.2.2.1]
      have := Real.log_lt_log hw_pos hw_lt
      norm_num [Complex.log_re] at *
      rw [lt_div_iff₀] at this <;> first | positivity | linarith
    have hopen : IsOpen { w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e) } :=
      isOpen_Ioi.preimage continuous_norm |> IsOpen.inter <| isOpen_Iio.preimage continuous_norm
    have := DorgeBauer.root_comp_holomorphic Q
      { w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < Real.exp (-Real.log B / e) } hopen
      (fun w ↦ w⁻¹ ^ e) (fun w ↦ g (-↑e * Complex.log w)) hφ hF
      (fun w hw ↦ hroot w hw.1 hw.2) (fun w hw ↦ ?_)
    · exact this.analyticOnNhd hopen
    · convert hQsep (w⁻¹ ^ e) _ using 1
      simp_all
      rw [lt_inv_comm₀] <;> try positivity
      · refine lt_of_lt_of_le (pow_lt_pow_left₀ hw.2 (norm_nonneg _) (by positivity)) ?_
        rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ (by positivity), Real.exp_neg,
          Real.exp_log (by positivity)]
      · exact pow_pos (norm_pos_iff.mpr hw.1) _
  · constructor
    · intro w hw₁ hw₂
      convert hg.2.2.1 (- (e : ℂ) * Complex.log w) _ using 1 <;>
        norm_num [Complex.exp_neg, Complex.exp_log, hw₁.ne']
      · ring_nf
        rw [Complex.exp_nat_mul, Complex.exp_log (by
            simp_all only [Metric.mem_ball, norm_pos_iff, ne_eq, not_false_eq_true])]
        ring_nf
      · rw [Complex.log_re]
        have := Real.log_lt_log hw₁ hw₂
        norm_num at *
        nlinarith [show (e : ℝ) ≥ 1 by norm_cast, mul_div_cancel₀ (-Real.log B) (by positivity : (e : ℝ) ≠ 0)]
    · intro x hx z hz
      have h_eq : H z = g (Complex.log z) := by
        apply DorgeBauer.branch_match_tail Q B hB hQsep T₁ hT1B H hcont hHroot g hg.1 hg.2.2.1 hg.2.1 x hx z hz
      have h_eq' : -(e : ℂ) * Complex.log (z⁻¹ ^ ((e : ℂ)⁻¹)) = Complex.log z := by
        apply DorgeBauer.cpow_neg_e_log e he z
        norm_num [Complex.normSq, Complex.norm_def] at *
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] at hz <;> nlinarith [sq_nonneg (z.re - x), sq_nonneg z.im]
      rw [h_eq, ← h_eq']

lemma ramified_root_section
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (_hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0)
    (_hnp : ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x)
    (T₁ : ℝ) (H : ℂ → ℂ) (hT1a : 2 * (T₀ : ℝ) ≤ T₁) (_hT1b : (2 : ℝ) ≤ T₁)
    (hcont : ∀ x : ℝ, T₁ ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)))
    (_hagree : ∀ y : ℝ, T₁ / 2 ≤ y → H (y : ℂ) = (g y : ℂ))
    (hHroot : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
        (P.map (evalIntPolyComplex z)).eval (H z) = 0) :
    ∃ (e : ℕ) (ρ : ℝ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧
      (2 * (T₀ : ℝ)) ≤ Tr ∧ (2 : ℝ) ≤ Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
          (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by
  -- `P` has positive `Y`-degree: a monic constant would have no roots, contradicting `hroot`.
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
  -- Separable radical reduction: `Q = radical P` is monic, divides `P`, has the same roots,
  -- and is separable on the annulus `{ z | B < ‖z‖ }`.
  obtain ⟨Q, B, hQmon, hQdvd, hB, hQsep, hiff⟩ :=
    ComplexSeparableReduction.exists_complex_separable_reduction P hP_monic hP_deg
  -- Enlarge the threshold so tail balls sit inside the annulus `{ ‖z‖ > B }`.
  set T₁' : ℝ := max T₁ (2 * B + 1) with hT1'def
  have hT1'a : T₁ ≤ T₁' := le_max_left _ _
  have hT1'B : 2 * B < T₁' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hcont' : ∀ x : ℝ, T₁' ≤ x → DiffContOnCl ℂ H (Metric.ball (x : ℂ) (x / 2)) :=
    fun x hx ↦ hcont x (le_trans hT1'a hx)
  have hHrootQ : ∀ x : ℝ, T₁' ≤ x → ∀ z ∈ Metric.ball (x : ℂ) (x / 2),
      (Q.map (evalIntPolyComplex z)).eval (H z) = 0 :=
    fun x hx z hz ↦ (hiff z (H z)).mpr (hHroot x (le_trans hT1'a hx) z hz)
  -- Pure monodromy core over the separable covering.
  obtain ⟨e, ρ, F, Tr, he, hρ, hBTr, hT1Tr, hFan, hFrootQ, hrel⟩ :=
    separable_ramified_root_section Q hQmon B hB hQsep T₁' H hT1'B hcont' hHrootQ
  have hTrge : T₁ ≤ Tr := le_trans hT1'a hT1Tr
  refine ⟨e, ρ, F, Tr, he, hρ, ?_, ?_, hTrge, hFan, ?_, hrel⟩
  · linarith [hT1a]
  · linarith
  · exact fun w hw0 hwρ ↦ (hiff ((w⁻¹) ^ e) (F w)).mp (hFrootQ w hw0 hwρ)

/-
**Finite-order pole bound for a ramified root section.**

A function `F` on a punctured disk `{ w | 0 < ‖w‖ < ρ }` (with `ρ ≤ 1`) that is, at each `w`,
a root of the *monic* specialised family at `z = (w⁻¹) ^ e`, automatically obeys a
finite-order pole bound `‖F w‖ ≤ Cf / ‖w‖ ^ Kf`. -/
lemma root_pole_bound
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) (hP_deg : 1 ≤ P.natDegree)
    (e : ℕ) (ρ : ℝ) (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (F : ℂ → ℂ)
    (hFroot : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
        (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0) :
    ∃ (Cf : ℝ) (Kf : ℕ), 0 ≤ Cf ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf := by
  -- Step 1: Coefficient growth bound
  obtain ⟨C, N, hC_nonneg, hC_bound⟩ :
      ∃ C N, 0 ≤ C ∧ ∀ z : ℂ, (P.map (evalIntPolyComplex z)).natDegree = P.natDegree ∧
        ∀ i < (P.map (evalIntPolyComplex z)).natDegree,
          ‖(P.map (evalIntPolyComplex z)).coeff i‖ ≤ C * (1 + ‖z‖) ^ N := by
    obtain ⟨C', N', hC'_nonneg, hC'_bound⟩ :
        ∃ C N, 0 ≤ C ∧ ∀ i < P.natDegree, ∀ z : ℂ,
          ‖((P.coeff i).map (Int.castRingHom ℂ)).eval z‖ ≤ C * (1 + ‖z‖) ^ N := by
      use ∑ i ∈ Finset.range P.natDegree,
            ∑ j ∈ Finset.range
                ((P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.natDegree) + 1),
              ‖ (P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.coeff) j‖,
        ∑ i ∈ Finset.range P.natDegree,
          ((P.coeff i |> Polynomial.map (Int.castRingHom ℂ) |> Polynomial.natDegree))
      refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun i hi z ↦ ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
            norm_nonneg (Polynomial.coeff (Polynomial.map (Int.castRingHom ℂ) (P.coeff i)) j))
          (Finset.mem_range.mpr hi))
        (by positivity))
      refine le_trans (complex_poly_eval_norm_le _ _) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg z])
        (Finset.single_le_sum
          (fun i _ ↦ Nat.zero_le (Polynomial.natDegree (Polynomial.map (Int.castRingHom ℂ) (P.coeff i))))
          (Finset.mem_range.mpr hi)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨C', N', hC'_nonneg, fun z ↦ ⟨?_, ?_⟩⟩
    · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero]
      simp_all
    · intro i hi
      specialize hC'_bound i
      simp_all [Polynomial.coeff_map]
      exact hC'_bound z
  -- Step 2: Cauchy bound per w
  have h_cauchy_bound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ 1 + P.natDegree * (C * (1 + ‖w⁻¹ ^ e‖) ^ N) := by
    intros w hw_pos hw_lt_ρ
    have hQz_monic : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).Monic := hP_monic.map _
    have hQz_deg : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).natDegree = P.natDegree := (hC_bound _).1
    have hQz_root : (P.map (evalIntPolyComplex (w⁻¹ ^ e))).IsRoot (F w) := hFroot w hw_pos hw_lt_ρ
    have hQz_bound : ∀ i < (P.map (evalIntPolyComplex (w⁻¹ ^ e))).natDegree,
        ‖(P.map (evalIntPolyComplex (w⁻¹ ^ e))).coeff i‖ ≤ C * (1 + ‖w⁻¹ ^ e‖) ^ N := (hC_bound _).2
    grind only [ComplexSeparableReduction.exists_complex_separable_reduction,
      cauchy_root_bound_max]
  -- Step 3: Turn ‖z‖ into a pole in ‖w‖
  have h_pole_bound : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
      1 + P.natDegree * (C * (1 + ‖w⁻¹ ^ e‖) ^ N) ≤ (1 + P.natDegree * C * 2 ^ N) / ‖w‖ ^ (e * N) := by
    intros w hw_pos hw_lt_ρ
    have h_norm_bound : (1 + ‖w⁻¹ ^ e‖) ^ N ≤ 2 ^ N / ‖w‖ ^ (e * N) := by
      have h_norm_base : (1 + ‖w⁻¹ ^ e‖) ≤ 2 / ‖w‖ ^ e := by
        norm_num at *
        rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw_pos) _)]
        nlinarith [pow_le_pow_of_le_one (norm_nonneg w) (by linarith) (show e ≥ 0 by positivity),
          inv_mul_cancel₀ (ne_of_gt (pow_pos (norm_pos_iff.mpr hw_pos) e))]
      calc (1 + ‖w⁻¹ ^ e‖) ^ N ≤ (2 / ‖w‖ ^ e) ^ N := pow_le_pow_left₀ (by positivity) h_norm_base N
        _ = 2 ^ N / ‖w‖ ^ (e * N) := by rw [div_pow, ← pow_mul]
    rw [le_div_iff₀ (by positivity)] at *
    nlinarith [show 0 ≤ (P.natDegree : ℝ) * C by positivity,
      show ‖w‖ ^ (e * N) ≤ 1 from pow_le_one₀ (by positivity) (by linarith)]
  exact ⟨1 + P.natDegree * C * 2 ^ N, e * N, by positivity,
    fun w hw hw' ↦ le_trans (h_cauchy_bound w hw hw') (h_pole_bound w hw hw')⟩

/-- **Monodromy of the algebraic function over the annulus at infinity (ramification
index form).**

This is the first of the two deep analytic inputs behind `puiseux_tail_of_root_growth`.  It
is now assembled from the isolated monodromy core `ramified_root_section` (the genuinely deep
covering-space input) and the provable Cauchy pole bound `root_pole_bound`. -/
lemma monodromy_ramification_index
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
    (C : ℝ) (N : ℕ) (_hC : 0 ≤ C)
    (_hgrowth : ∀ x : ℝ, T₁ ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
        ‖H z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ (e : ℕ) (ρ Cf : ℝ) (Kf : ℕ) (F : ℂ → ℂ) (Tr : ℝ),
      1 ≤ e ∧ 0 < ρ ∧ 0 ≤ Cf ∧
      (2 * (T₀ : ℝ)) ≤ Tr ∧ (2 : ℝ) ≤ Tr ∧ T₁ ≤ Tr ∧
      AnalyticOnNhd ℂ F {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < ρ} ∧
      (∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ → ‖F w‖ ≤ Cf / ‖w‖ ^ Kf) ∧
      (∀ x : ℝ, Tr ≤ x → ∀ z ∈ Metric.sphere (x : ℂ) (x / 2),
          H z = F (z⁻¹ ^ ((e : ℂ)⁻¹))) := by
  -- Degree of `P` is at least one: it has the complex root `H (T₁)` at `z = T₁`.
  have hP_deg : 1 ≤ P.natDegree := by
    by_contra hdeg
    push_neg at hdeg
    have hz0 : (P.map (evalIntPolyComplex (T₁ : ℂ))).eval (H (T₁ : ℂ)) = 0 :=
      hHroot T₁ le_rfl (T₁ : ℂ) (Metric.mem_ball_self (by linarith))
    have hmoniceval : (P.map (evalIntPolyComplex (T₁ : ℂ))).eval (H (T₁ : ℂ)) = 1 := by
      have hpeq : P = 1 := hP_monic.natDegree_eq_zero.mp (Nat.lt_one_iff.mp hdeg)
      simp [hpeq]
    rw [hmoniceval] at hz0
    exact one_ne_zero hz0
  -- Deep monodromy core: the ramified single-valued root section on a punctured disk.
  obtain ⟨e, ρ₀, F, Tr, he, hρ₀, hTra, hTrb, hTrT1, hFan₀, hFroot, hrel⟩ :=
    ramified_root_section P hP_monic T₀ g hg hroot hnp T₁ H hT1a hT1b hcont hagree hHroot
  -- Shrink the radius to `≤ 1` so the Cauchy pole bound applies.
  set ρ : ℝ := min ρ₀ 1 with hρdef
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hρle₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρle1 : ρ ≤ 1 := min_le_right _ _
  have hFroot' : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < ρ →
      (P.map (evalIntPolyComplex ((w⁻¹) ^ e))).eval (F w) = 0 :=
    fun w hw0 hwρ ↦ hFroot w hw0 (lt_of_lt_of_le hwρ hρle₀)
  obtain ⟨Cf, Kf, hCf, hbound⟩ :=
    root_pole_bound P hP_monic hP_deg e ρ hρ0 hρle1 F hFroot'
  refine ⟨e, ρ, Cf, Kf, F, Tr, he, hρ0, hCf, hTra, hTrb, hTrT1, ?_, hbound, hrel⟩
  exact hFan₀.mono (fun w hw ↦ ⟨hw.1, lt_of_lt_of_le hw.2 hρle₀⟩)

end DorgeBauer

end KLOS.HilbertQ

end
