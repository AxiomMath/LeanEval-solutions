/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauer.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Cases
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.ResolventConstruction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerAlgebra

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: integer-root locus

Specializations at integers, small-root sublinear count, covering lemmas and the
large-magnitude window for integer roots of specializations.
-/

open _root_.Polynomial

open ResolventConstruction

/-
**Dörge's density estimate** (the quantitative core of HIT):
For `f ∈ ℚ[T][X]` monic and irreducible of degree `d ≥ 2` in `X`, and `1 ≤ k < d`,
the set of integers `t` for which `f(t, X)` has a monic factor of degree `k`
grows sublinearly in `[-N, N]`.

More precisely, the number of such `t ∈ [-N, N]` is `O(N^{1-1/d})`, where `d = deg_X f`.

Key helper: for an irreducible polynomial f(T, X) monic of degree d ≥ 2 in X,
the specialization f(T, x₀) at any integer x₀ is a nonzero polynomial in T.
This is because (X - x₀) cannot divide the irreducible f when deg_X f ≥ 2. -/
lemma specialization_at_int_nonzero
    (f : Polynomial (Polynomial ℚ)) (hf_irr : Irreducible f)
    (hf_deg : 2 ≤ f.natDegree) (x₀ : ℤ) :
    (f.eval (Polynomial.C (x₀ : ℚ))) ≠ 0 := by
  -- Since `f` is irreducible of degree at least 2, `(X - C x₀)` cannot divide `f` in `ℚ[T][X]`.
  have h_not_div : ¬(Polynomial.X - Polynomial.C (Polynomial.C (x₀ : ℚ)) ∣ f) := by
    contrapose! hf_deg
    have := Polynomial.degree_le_of_dvd hf_deg
    simp_all
    cases hf_deg
    simp_all
    rw [irreducible_mul_iff] at hf_irr
    rcases hf_irr with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;>
      have := Polynomial.degree_eq_zero_of_isUnit h₂ <;> simp_all
    · rw [Polynomial.natDegree_mul'] <;> norm_num [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq this)]
      · exact ⟨Polynomial.X_sub_C_ne_zero _, by rename_i h; subst h; apply Aesop.BuiltinRules.not_intro; intro a; subst a; simp_all only [isUnit_zero_iff, zero_ne_one]⟩
    · refine absurd this ?_
      erw [Polynomial.degree_X_sub_C]
      norm_num
  exact fun h ↦ h_not_div <| Polynomial.dvd_iff_isRoot.mpr h

/-- The composite ring hom `ℤ[T] → ℚ(T)`, factoring through `ℤ[T] → ℚ[T] → Frac(ℚ[T])`.
Used to phrase "`P` has no root in the rational function field `ℚ(T)`". -/
def toRatFunc : Polynomial ℤ →+* FractionRing (Polynomial ℚ) :=
  (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp
    (mapRingHom (Int.castRingHom ℚ))

/-- **Evaluation commutes**: evaluating `P ∈ ℤ[T][Y]` at `T := t` then `Y := y` equals
evaluating at `Y := y` (giving the value polynomial `P(T, y) ∈ ℤ[T]`) then at `T := t`. -/
lemma eval_map_evalRingHom_eq (P : Polynomial (Polynomial ℤ)) (t y : ℤ) :
    (P.map (Polynomial.evalRingHom t)).eval y = (P.eval (Polynomial.C y)).eval t := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_eval_map, Polynomial.eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.eval₂_monomial]

/-- For `P` with no root in `ℚ(T)`, the value polynomial `P(T, y) = P.eval (C y) ∈ ℤ[T]`
is nonzero for every integer `y`: otherwise the constant `y ∈ ℚ(T)` would be a root of
`P.map toRatFunc`. -/
lemma eval_C_ne_zero_of_no_root
    (P : Polynomial (Polynomial ℤ))
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a)
    (y : ℤ) : P.eval (Polynomial.C y) ≠ 0 := by
  intro h
  apply hP_no_root (toRatFunc (Polynomial.C y))
  unfold Polynomial.IsRoot
  have : (P.map toRatFunc).eval (toRatFunc (Polynomial.C y))
      = toRatFunc (P.eval (Polynomial.C y)) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [this, h, map_zero]

/-
**Small-root part (elementary).** For `P ∈ ℤ[T][Y]` with no root in `ℚ(T)`, the number
of integers `t ∈ [-N, N]` for which the specialization `P(t, Y)` has an *integer* root `y`
with `y² ≤ N` is `O(N^{1/2})`.

This part is completely elementary: for each fixed integer `y`, the value polynomial
`P(T, y) ∈ ℤ[T]` is nonzero (`eval_C_ne_zero_of_no_root`), so it has at most `deg_T P` many
roots `t`; there are only `O(√N)` admissible values `y` with `y² ≤ N`.
-/
lemma int_root_locus_small_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, y ^ 2 ≤ (N : ℤ) ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
  -- Let `m := ∑_(i=0)^(P.natDegree) (P.coeff i).natDegree`.
  set m := ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natDegree
  refine ⟨3 * (m + 1), ?_, ?_⟩ <;> norm_num
  · positivity
  · intro N hN_pos
    set s := Nat.sqrt N
    have h_card :
        Set.ncard ({t : ℤ | ∃ y : ℤ, y^2 ≤ (N : ℤ) ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (2 * s + 1) * m := by
      have h_card_y : ∀ y : ℤ, y^2 ≤ (N : ℤ) →
          Set.ncard ({t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ m := by
        intro y hy
        have hQ_nonzero : P.eval (Polynomial.C y) ≠ 0 := by
          apply eval_C_ne_zero_of_no_root P hP_no_root y
        have hQ_natDegree : (P.eval (Polynomial.C y)).natDegree ≤ m := by
          rw [Polynomial.eval_eq_sum_range]
          refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le ?_)
          intro i hi
          by_cases hi' : P.coeff i = 0 <;> simp_all
          refine le_trans ?_
            (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Polynomial.natDegree (P.coeff i)))
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
          exact le_trans (Polynomial.natDegree_mul_le ..) (by norm_num)
        have hQ_roots :
            Set.ncard ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤
              (P.eval (Polynomial.C y)).natDegree := by
          have hQ_finset :
              Set.ncard ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤
                (P.eval (Polynomial.C y)).roots.toFinset.card := by
            rw [← Set.ncard_coe_finset]
            apply Set.ncard_le_ncard
            · intro t ht
              simp_all
            · exact Finset.finite_toSet _
          exact hQ_finset.trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
        have heq : ({t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) =
            ({t : ℤ | (P.eval (Polynomial.C y)).IsRoot t} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) := by
          ext t
          simp [eval_map_evalRingHom_eq]
        rw [heq]
        exact hQ_roots.trans hQ_natDegree
      have h_card_union :
          Set.ncard (⋃ y ∈ Finset.Icc (-(s : ℤ)) (s : ℤ),
            {t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (2 * s + 1) * m := by
        have h_card_S : ∀ {S : Finset ℤ}, (∀ y ∈ S, y^2 ≤ (N : ℤ)) →
            Set.ncard (⋃ y ∈ S, {t : ℤ | (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
              Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ S.card * m := by
          intros S hS
          induction' S using Finset.induction with y S hyS ih <;> simp_all
          exact le_trans (Set.ncard_union_le _ _) (by linarith [h_card_y y hS.1])
        refine le_trans (h_card_S ?_) ?_
        · exact fun y hy ↦ by nlinarith [Finset.mem_Icc.mp hy, Nat.sqrt_le N]
        · have h2 : ((s : ℤ) + 1 - -(s : ℤ)).toNat = 2 * s + 1 := by omega
          rw [Int.card_Icc, h2]
      refine le_trans ?_ h_card_union
      fapply Set.ncard_le_ncard
      · intro t ht
        obtain ⟨y, hy₁, hy₂⟩ := ht.1
        refine Set.mem_iUnion₂.mpr ⟨y, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hy₂, ht.2⟩
        · nlinarith [Nat.lt_succ_sqrt N]
        · nlinarith [Nat.lt_succ_sqrt N]
      · exact Set.Finite.subset (Set.finite_Icc (-N : ℤ) N) fun x hx ↦ by simp_all only [IsRoot.def, Finset.mem_Icc, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, exists_and_left, exists_prop, m, s]
                                                                          obtain ⟨w, h⟩ := hx
                                                                          obtain ⟨left, right⟩ := h
                                                                          obtain ⟨left_1, right⟩ := right
                                                                          obtain ⟨left_2, right⟩ := right
                                                                          obtain ⟨left_2, right_1⟩ := left_2
                                                                          simp_all only [and_self]
    refine le_trans (Nat.cast_le.mpr h_card) ?_
    norm_num [← Real.sqrt_eq_rpow]
    nlinarith only [show (s : ℝ) ≤ Real.sqrt N by exact Real.le_sqrt_of_sq_le <| mod_cast Nat.sqrt_le' N,
      show (1 : ℝ) ≤ Real.sqrt N by exact Real.le_sqrt_of_sq_le <| mod_cast hN_pos,
      Real.mul_self_sqrt <| Nat.cast_nonneg N]

/-
**Root-magnitude bound (Step 1 towards `int_root_locus_large_sublinear`).**

For `P ∈ ℤ[T][Y]` monic in `Y`, every integer root `y` of the specialization `P(t, ·)`
satisfies Cauchy's bound
`|y| ≤ 1 + ∑_{i < deg_Y P} |c_i(t)|`, where `c_i = P.coeff i ∈ ℤ[T]`.

Since each `c_i` is a fixed integer polynomial, for `|t| ≤ N` the right-hand side is bounded
by `K · N^e` (with `e = max_i deg_T c_i` and `K` a constant), so *every* integer root of
`P(t, ·)` has magnitude polynomial in `N`. This is precisely the input that confines the
"large" roots to the window `√N < |y| ≤ K·N^e` in the sparsity estimate
`int_root_locus_large_sublinear`.
-/
lemma int_root_specialization_abs_le
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (t y : ℤ) (hy : (P.map (Polynomial.evalRingHom t)).IsRoot y) :
    (|y| : ℝ) ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ((|(P.coeff i).eval t| : ℤ) : ℝ) := by
  -- Apply the Cauchy bound to the polynomial `P(t, Y)`.
  convert cauchy_root_bound
    (p := Polynomial.map (algebraMap ℤ ℂ) (P.map (Polynomial.evalRingHom t))) _
    (α := (y : ℂ)) _ using 1 <;>
    norm_num [Polynomial.coeff_map]
  · rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] <;> norm_num [hP_monic]
    intro h
    simp_all [Polynomial.ext_iff]
    specialize h (Polynomial.natDegree P)
    simp_all
  · exact Polynomial.Monic.map (Int.castRingHom ℂ) (Polynomial.Monic.map (Polynomial.evalRingHom t) hP_monic)
  · exact hy

/-
**Combination lemma: a finite cover by sublinear sets is sublinear.**

If a family of integer sets `S N` is, for every `N`, covered by finitely many sets
`T 0 N, …, T (n-1) N`, each of which is finite and grows sublinearly
(`#(T j N) ≤ C_j · N^{α_j}` with `α_j < 1`), then `S N` itself grows sublinearly.

This is the elementary book-keeping step that lets us assemble the per-branch estimates of
`int_root_locus_large_cover` into the single bound of `int_root_locus_large_sublinear`.
Take `α = maxⱼ α_j < 1` and `C = ∑ⱼ C_j`.
-/
lemma sublinear_finite_cover {n : ℕ} (S : ℕ → Set ℤ) (T : Fin n → ℕ → Set ℤ)
    (hcover : ∀ N : ℕ, S N ⊆ ⋃ j, T j N)
    (hTfin : ∀ (j : Fin n) (N : ℕ), (T j N).Finite)
    (hsub : ∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) :
    ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
        (Set.ncard (S N) : ℝ) ≤ C * (N : ℝ) ^ α := by
  -- For each j, obtain the constants C_j and α_j from the hypothesis hsub.
  obtain ⟨C, α, hC_pos, hα_nonneg, hα_lt_1, h_bound⟩ :
      ∃ (C : Fin n → ℝ) (α : Fin n → ℝ), (∀ j, 0 < C j) ∧ (∀ j, 0 ≤ α j) ∧ (∀ j, α j < 1) ∧
        (∀ j, ∀ N : ℕ, 0 < N → (Set.ncard (T j N)) ≤ C j * (N : ℝ) ^ (α j)) := by
    exact ⟨fun j ↦ Classical.choose (hsub j),
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.left,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.left,
      fun j ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.right |> And.left,
      fun j N hN ↦ Classical.choose_spec (hsub j) |> Classical.choose_spec |> And.right |> And.right
        |> And.right |> fun h ↦ h N hN⟩
  by_cases hn : n = 0
  · subst hn
    use 1, 0
    simp_all
  · refine ⟨∑ j, C j,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩) fun j ↦ α j,
      ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Finset.sum_nonneg, hC_pos, hα_nonneg, hα_lt_1]
    · exact Finset.sum_pos (fun _ _ ↦ hC_pos _) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    · exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    · intro N hN_pos
      have h_card_union : (Set.ncard (⋃ j, T j N)) ≤ ∑ j, (Set.ncard (T j N)) :=
        Set.ncard_iUnion_le_of_fintype _
      refine le_trans ?_ (le_trans (Nat.cast_le.mpr h_card_union) ?_)
      · gcongr
        · exact Set.finite_iUnion fun j ↦ hTfin j N
        · exact hcover N
      · push_cast [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦
          le_trans (h_bound i N hN_pos)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (mod_cast hN_pos)
                (Finset.le_sup' (fun j ↦ α j) (Finset.mem_univ i)))
              (le_of_lt (hC_pos i)))

/-
**Magnitude window (Step 2, elementary).**

For `P ∈ ℤ[T][Y]` monic in `Y`, there are constants `K > 0` and an exponent `e` such that
for `|t| ≤ N` every integer root `y` of the specialization `P(t, ·)` satisfies
`|y| ≤ K · N^e`.

This is the direct consequence of Cauchy's bound `int_root_specialization_abs_le`
(`|y| ≤ 1 + ∑_{i<deg_Y P} |c_i(t)|`) together with the polynomial growth of each fixed
integer coefficient polynomial `c_i = P.coeff i` on `|t| ≤ N`. Combined with the defining
inequality `N < y²` of the large-root locus, it confines the large roots to the window
`√N < |y| ≤ K · N^e`, so that only finitely many branch values are relevant for each `N`.
-/
lemma int_root_large_magnitude_window
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic) :
    ∃ (K : ℝ) (e : ℕ), 0 < K ∧ ∀ (N : ℕ), 0 < N → ∀ t : ℤ, -(N : ℤ) ≤ t → t ≤ (N : ℤ) →
      ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y → (|y| : ℝ) ≤ K * (N : ℝ) ^ e := by
  obtain ⟨K, e, hK⟩ :
      ∃ K e : ℤ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ t : ℤ, -↑N ≤ t → t ≤ ↑N →
        ∀ y : ℤ, (map (evalRingHom t) P).IsRoot y →
          |(y : ℝ)| ≤ 1 + ∑ i ∈ Finset.range P.natDegree,
            (∑ j ∈ Finset.range ((P.coeff i).natDegree + 1), |(P.coeff i).coeff j| : ℝ) *
              (N : ℝ) ^ ((P.coeff i).natDegree) := by
    refine ⟨1, 0, by norm_num,
      fun N hN t ht₁ ht₂ y hy ↦ le_trans (int_root_specialization_abs_le P hP_monic t y hy) ?_⟩
    gcongr
    rw [Polynomial.eval_eq_sum_range]
    norm_cast
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    norm_num [abs_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) _ |> le_trans
          <| pow_le_pow_right₀ (by linarith) <| Finset.mem_range_succ_iff.mp hi) <| abs_nonneg _
  refine ⟨1 + ∑ i ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range ((P.coeff i |> Polynomial.natDegree) + 1),
      |(P.coeff i |> Polynomial.coeff) j|,
    ∑ i ∈ Finset.range P.natDegree, (P.coeff i |> Polynomial.natDegree), ?_, ?_⟩ <;> norm_num
  · exact add_pos_of_pos_of_nonneg zero_lt_one <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · intro N hN t ht₁ ht₂ y hy
    have := hK.2 N hN t ht₁ ht₂ y hy
    simp_all [add_mul, Finset.sum_mul]
    refine le_trans this (add_le_add ?_ ?_)
    · exact_mod_cast Nat.one_le_pow _ _ hN
    · exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (mod_cast hN)
            (Finset.single_le_sum (fun a _ ↦ Nat.zero_le (Polynomial.natDegree (P.coeff a))) hi))
          (abs_nonneg _)


end KLOS.HilbertQ

end
