/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), part of file InverseGalois/Hilbert/Analytic/DorgeBauerPuiseux.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerPuiseuxData

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: real algebraic branches at infinity

Classification of real root branches, existence of the real Puiseux branches on a tail, sign of the derivative, and the assembled `+∞` branch package `large_root_branch_data`. -/

open _root_.Polynomial ResolventConstruction

lemma real_root_branch_classify
    (P : Polynomial (Polynomial ℤ)) (hP_monic : P.Monic)
    (T₀ : ℤ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ⊤ g (Set.Ici (T₀ : ℝ)))
    (hroot : ∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (g x) = 0) :
    (∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x) ∨
    (∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m g x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m)))) := by
  -- The dichotomy is a case split on whether `g` is eventually a polynomial; the
  -- non-polynomial case is exactly the deep Newton–Puiseux input
  -- `real_root_branch_puiseux_data`.
  by_cases hpoly : ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g x = q.eval x
  · exact Or.inl hpoly
  · exact Or.inr (real_root_branch_puiseux_data P hP_monic T₀ g hg hroot hpoly)

/-- **Newton–Puiseux existence of the real algebraic branches at infinity (deep analytic
core).**

This is the cleaned-up analytic core behind `real_algebraic_branches`.  For `P` monic in
`Y` of `Y`-degree `≥ 2` with no root in `ℚ(T)`, there are finitely many real branch
functions `g j`, `C^∞` on a tail `[T₀, ∞)`, tagged `good`/`bad` (`kind`), such that:

* **good branches** carry the Newton–Puiseux leading derivative asymptotic with `c j ≠ 0`
  and a non-natural exponent `s j ∉ ℕ` (this includes negative-integer leading exponents,
  which are `∉ ℕ`);
* **bad branches** are *exactly a real polynomial* `q` on the tail (`g j = q` there) and are
  genuine real roots of `P` there (`P(x, q(x)) = 0`).  This is the honest Newton–Puiseux
  dichotomy: a branch either has a surviving non-integer exponent (good) or has only
  non-negative integer exponents, i.e. is a polynomial (bad);
* together the branches cover every integer root of `P(t, ·)` for `t ≥ T₀`.

Unlike the packaged `real_algebraic_branches`, this core does *not* assert finiteness of the
integer values of the bad branches: that number-theoretic step is discharged in
`real_algebraic_branches` from this core using `realPoly_ratl_of_infinite_int_values` and
`ratl_eventual_root_gives_ratFunc_root`. -/
lemma real_branches_puiseux
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (_hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (kind : Fin n → Prop)
      (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, kind j → c j ≠ 0) ∧
      (∀ j, kind j → ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, kind j → ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ j, ¬ kind j → ∃ q : Polynomial ℝ,
          (∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x) ∧
          (∀ x : ℝ, (T₀ : ℝ) ≤ x → (P.map (evalIntPolyReal x)).eval (q.eval x) = 0)) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  classical
  -- Construction kernel: smooth real root branches covering all integer roots.
  obtain ⟨n, T₀, g, hT₀, hcd, hroot, hcov⟩ := real_root_branches_cover P hP_monic hP_deg
  -- A branch is `good` (`kind j`) exactly when it is NOT eventually a polynomial.
  set kind : Fin n → Prop :=
    fun j ↦ ¬ ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x with hkind
  -- Classification kernel supplies the good-branch asymptotic data whenever `kind j`.
  have hgood : ∀ j, kind j → ∃ (s c : ℝ) (m₀ : ℕ), c ≠ 0 ∧ (∀ i : ℕ, s ≠ (i : ℝ)) ∧
      ∀ m : ℕ, m₀ ≤ m →
        Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s - (m : ℝ)))
          Filter.atTop (nhds (c * Polynomial.eval s (descPochhammer ℝ m))) := by
    intro j hj
    rcases real_root_branch_classify P hP_monic T₀ (g j) (hcd j) (hroot j) with hbad | hgood
    · exact absurd hbad hj
    · exact hgood
  choose! s c m₀ hgood' using hgood
  refine ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, ?_, ?_, ?_, ?_, hcov⟩
  · exact fun j hj ↦ (hgood' j hj).1
  · exact fun j hj ↦ (hgood' j hj).2.1
  · exact fun j hj ↦ (hgood' j hj).2.2
  · intro j hj
    have hq : ∃ q : Polynomial ℝ, ∀ x : ℝ, (T₀ : ℝ) ≤ x → g j x = q.eval x := not_not.mp hj
    obtain ⟨q, hq⟩ := hq
    refine ⟨q, hq, fun x hx ↦ ?_⟩
    rw [← hq x hx]
    exact hroot j x hx

/-
**Existence of the real algebraic branches at infinity, split into good and bad
branches (deep analytic input).**

For `P ∈ ℤ[T][Y]` monic in `Y` of `Y`-degree `≥ 2` with no root in `ℚ(T)`, there are
finitely many real branch functions `g j` defined and `C^∞` on a tail `[T₀, ∞)`, together
covering every integer root of `P(t, ·)` for `t ≥ T₀`.  Each branch is tagged by a
predicate `kind j`:

* **good branches** (`kind j`) carry the genuine Newton–Puiseux leading derivative
  asymptotic for all high-order derivatives
  `(g j)⁽ᵐ⁾(x) ∼ c j · (descPochhammer ℝ m).eval (s j) · x^{s j − m}`  (`m ≥ m₀ j`),
  with nonzero coefficient `c j ≠ 0` and a non-natural exponent `s j ∉ ℕ`;
* **bad branches** (`¬ kind j`) are the branches that are eventually a polynomial with an
  irrational coefficient (a rational one would be a `ℚ(T)`-root, excluded by
  `hP_no_root`); such a polynomial takes an integer value at only finitely many integers,
  so on a large enough tail `[T₀,∞)` a bad branch never takes an integer value:
  `¬ ∃ z : ℤ, g j t = z`. -/
lemma real_algebraic_branches
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (kind : Fin n → Prop)
      (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, kind j → c j ≠ 0) ∧
      (∀ j, kind j → ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, kind j → ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ j, ¬ kind j → ∀ t : ℤ, T₀ ≤ t → ¬ ∃ z : ℤ, g j (t : ℝ) = (z : ℝ)) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hbadpoly, hcov⟩ :=
    real_branches_puiseux P hP_monic hP_deg hP_no_root
  obtain ⟨T₁, hT₁⟩ :
      ∃ T₁ : ℤ, T₀ ≤ T₁ ∧
        ∀ j : Fin n, ¬ kind j → ∀ t : ℤ, T₁ ≤ t → ¬∃ z : ℤ, g j (t : ℝ) = (z : ℝ) := by
    have hT₁_exists : ∀ j : Fin n, ¬ kind j →
        ∃ T₁ : ℤ, T₀ ≤ T₁ ∧ ∀ t : ℤ, T₁ ≤ t → ¬∃ z : ℤ, g j (t : ℝ) = (z : ℝ) := by
      intro j hj
      obtain ⟨q, hq⟩ := hbadpoly j hj
      have hq_inf : Set.Finite {t : ℤ | ∃ z : ℤ, q.eval (t : ℝ) = (z : ℝ)} := by
        by_contra h_inf_int_roots
        obtain ⟨q', hq'⟩ := realPoly_ratl_of_infinite_int_values q h_inf_int_roots
        obtain ⟨a, ha⟩ := ratl_eventual_root_gives_ratFunc_root P (T₀ : ℝ) q' (by simp_all)
        exact hP_no_root a ha
      obtain ⟨T₁, hT₁⟩ := hq_inf.bddAbove
      refine ⟨Max.max T₀ (T₁ + 1), le_max_left _ _, fun t ht ⟨z, hz⟩ ↦ ?_⟩
      have ht' : (T₀ : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_left _ _) ht
      have hz' : q.eval (t : ℝ) = (z : ℝ) := by
        rw [← hq.1 t ht']
        exact hz
      linarith [hT₁ ⟨z, hz'⟩, le_max_right T₀ (T₁ + 1)]
    choose! T₁ hT₁₁ hT₁₂ using hT₁_exists
    use sSup (Set.range T₁) ⊔ T₀
    refine ⟨le_max_right _ _, fun j hj t ht ↦ ?_⟩
    exact hT₁₂ j hj t <| le_trans (le_csSup (Set.finite_range T₁).bddAbove <|
      Set.mem_range_self j) <| le_trans (le_max_left _ _) ht
  use n, T₁, g, kind, s, c, m₀
  refine ⟨by linarith, fun j ↦ ?_, hc, hs, hasymp, hT₁.2,
    fun t ht y hy ↦ hcov t (by linarith) y hy⟩
  exact (hcd j).mono <| Set.Ici_subset_Ici.mpr <| mod_cast by linarith

/-- **Existence of the real Puiseux branches at infinity with leading derivative
asymptotics.**

This is the shape consumed by `real_branches_on_tail`: finitely many real branch functions
`g j`, `C^∞` on a tail `[T₀, ∞)`, *each* carrying the leading power asymptotic
`(g j)⁽ᵐ⁾(x) ∼ c j · (descPochhammer ℝ m).eval (s j) · x^{s j − m}` with `c j ≠ 0` and
`s j ∉ ℕ`, and together covering every integer root of `P(t, ·)` for `t ≥ T₀`. -/
lemma branch_leading_asymptotics
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T₀ : ℤ) (g : Fin n → ℝ → ℝ) (s c : Fin n → ℝ) (m₀ : Fin n → ℕ),
      1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ ⊤ (g j) (Set.Ici (T₀ : ℝ))) ∧
      (∀ j, c j ≠ 0) ∧
      (∀ j, ∀ i : ℕ, s j ≠ (i : ℝ)) ∧
      (∀ j, ∀ m : ℕ, m₀ j ≤ m →
          Filter.Tendsto (fun x ↦ iteratedDeriv m (g j) x / x ^ (s j - (m : ℝ)))
            Filter.atTop (nhds (c j * Polynomial.eval (s j) (descPochhammer ℝ m)))) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  classical
  obtain ⟨n, T₀, g, kind, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hbad, hcov⟩ :=
    real_algebraic_branches P hP_monic hP_deg hP_no_root
  refine ⟨n, T₀,
    fun j ↦ if kind j then g j else dummyBranch,
    fun j ↦ if kind j then s j else (1 / 2 : ℝ),
    fun j ↦ if kind j then c j else 1,
    fun j ↦ if kind j then m₀ j else 0,
    hT₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hk : kind j
    · simpa only [if_pos hk] using hcd j
    · simpa only [if_neg hk] using dummyBranch_contDiffOn_top T₀ hT₀
  · intro j
    by_cases hk : kind j
    · simpa only [if_pos hk] using hc j hk
    · simp only [if_neg hk]
      norm_num
  · intro j i
    by_cases hk : kind j
    · simpa only [if_pos hk] using hs j hk i
    · simp only [if_neg hk]
      intro hi
      have h1 : (1 : ℝ) = 2 * i := by linarith
      have h2 : (1 : ℤ) = 2 * i := by exact_mod_cast h1
      omega
  · intro j m hm
    by_cases hk : kind j
    · simp only [if_pos hk] at hm ⊢
      exact hasymp j hk m hm
    · simp only [if_neg hk] at hm ⊢
      exact dummyBranch_deriv_asymptotic m
  · intro t ht y hy
    obtain ⟨j, hj⟩ := hcov t ht y hy
    have hkj : kind j := by
      by_contra hk
      exact hbad j hk t ht ⟨y, hj⟩
    refine ⟨j, ?_⟩
    simp only [if_pos hkj]
    exact hj

lemma real_branches_on_tail
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j,
          ContDiffOn ℝ (k + 1) (g j) (Set.Ici (T₀ : ℝ)) ∧
          ((∀ x ∈ Set.Ioi (T₀ : ℝ), 0 < iteratedDerivWithin (k + 1) (g j) (Set.Ici (T₀ : ℝ)) x) ∨
            (∀ x ∈ Set.Ioi (T₀ : ℝ), iteratedDerivWithin (k + 1) (g j) (Set.Ici (T₀ : ℝ)) x < 0)) ∧
          Filter.Tendsto (iteratedDerivWithin k (g j) (Set.Ici (T₀ : ℝ))) Filter.atTop (nhds 0) ∧
          (∃ sj Lj : ℝ, sj < (k : ℝ) ∧
            Filter.Tendsto (fun x ↦ iteratedDeriv k (g j) x / x ^ (sj - (k : ℝ)))
              Filter.atTop (nhds Lj))) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, T₀, g, s, c, m₀, hT₀, hcd, hc, hs, hasymp, hcov⟩ :=
    branch_leading_asymptotics P hP_monic hP_deg hP_no_root
  choose k₀ hk₀ using fun j ↦
    asymptotic_deriv_analytic_package (g j) (s j) (c j) (hc j) (hs j) (m₀ j) (hasymp j)
  refine ⟨n, Finset.univ.sup k₀ ⊔ 2 ⊔ Finset.univ.sup (fun j ↦ m₀ j + ⌈s j⌉₊ + 1),
    ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · intro k hk
    have hT₀R : (T₀ : ℝ) ≥ 1 := by norm_cast
    have hkk₀ : ∀ j, k₀ j ≤ k := fun j ↦
      le_trans (Finset.le_sup (f := k₀) (Finset.mem_univ j))
        (le_trans (le_max_left _ 2) (le_trans (le_max_left _ _) hk))
    have hkB : ∀ j, m₀ j + ⌈s j⌉₊ + 1 ≤ k := fun j ↦
      le_trans (Finset.le_sup (f := fun j ↦ m₀ j + ⌈s j⌉₊ + 1) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hk)
    have hkm₀ : ∀ j, m₀ j ≤ k := fun j ↦ by
      have := hkB j
      omega
    have hkss : ∀ j, (s j) < (k : ℝ) := fun j ↦ by
      have h1 : (s j) ≤ (⌈s j⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈s j⌉₊ + 1 ≤ k := by
        have := hkB j
        omega
      have h2' : ((⌈s j⌉₊ : ℝ)) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
      linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ j : Fin n, ∃ T₁ : ℝ, T₁ ≤ M ∧
        ((∀ x, T₁ < x → 0 < iteratedDeriv (k + 1) (g j) x) ∨
          (∀ x, T₁ < x → iteratedDeriv (k + 1) (g j) x < 0)) ∧
        Filter.Tendsto (iteratedDeriv k (g j)) Filter.atTop (nhds 0) := by
      choose! T₁ hT₁ using fun j ↦ (hk₀ j).2 k (hkk₀ j)
      exact ⟨⨆ j, T₁ j, fun j ↦ ⟨T₁ j, le_ciSup (Finite.bddAbove_range T₁) j, hT₁ j⟩⟩
    refine ⟨⌈M⌉₊ + T₀ ^ 2, g, ?_, ?_, ?_⟩ <;> norm_num
    · apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
      nlinarith
    · intro j
      obtain ⟨T₁, hT₁₁, hT₁₂, hT₁₃⟩ := hM j
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (ContDiffOn.mono (hcd j)
          (Set.Ici_subset_Ici.mpr <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
      · rcases hT₁₂ with h | h
        · left
          intro x hx
          rw [iteratedDerivWithin_eq_iteratedDeriv]
          · exact h x (by nlinarith [Nat.le_ceil M, hT₀R])
          · exact uniqueDiffOn_Ici _
          · have := hcd j
            exact (this.contDiffAt
              (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
          · exact le_of_lt hx
        · right
          intro x hx
          convert h x _ using 1
          · rw [iteratedDerivWithin_eq_iteratedDeriv]
            · exact uniqueDiffOn_Ici _
            · have := hcd j
              exact (this.contDiffAt
                (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
            · exact le_of_lt hx
          · nlinarith [Nat.le_ceil M, hT₀R]
      · apply hT₁₃.congr'
        filter_upwards [Filter.eventually_gt_atTop (⌈M⌉₊ + T₀ ^ 2 : ℝ)] with x hx
        rw [iteratedDerivWithin_eq_iteratedDeriv]
        · exact uniqueDiffOn_Ici _
        · exact ((hcd j).contDiffAt
            (Ici_mem_nhds <| by nlinarith [Nat.le_ceil M, hT₀R])).of_le (by norm_num)
        · exact le_of_lt hx
      · refine ⟨s j, hkss j, c j * Polynomial.eval (s j) (descPochhammer ℝ k), ?_⟩
        exact hasymp j k (hkm₀ j)
    · exact fun t ht y hy ↦ hcov t (by nlinarith [Nat.le_ceil M]) y hy

/-
**Power-decay of a branch from its leading asymptotic ratio.**

If a smooth function `g` on `[1,∞)` agrees, on a tail `[T₁,∞)`, with a branch `f` whose
`k`-th derivative has a *bounded* leading ratio
`f⁽ᵏ⁾(x) / x^{s-k} → L` at infinity, and `s < k`, then `g` satisfies `HasKDerivDecay g k`:
`|g⁽ᵏ⁾(x)| ≤ C₀·x^{-(k-s)}` on `[1,∞)` with `k - s > 0`.  On the tail the bound comes from
the convergent ratio (`|f⁽ᵏ⁾(x)| ≤ (|L|+1)·x^{s-k}` eventually, transported to `g` via the
agreement and `iteratedDerivWithin = iteratedDeriv` on the interior); on the compact initial
segment `[1,T*]` it comes from continuity of `g⁽ᵏ⁾` (from `ContDiffOn`).
-/
lemma hasKDerivDecay_of_agree_ratio
    (g f : ℝ → ℝ) (k : ℕ) (s L T₁ : ℝ)
    (hks : s < (k : ℝ))
    (hcd : ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)))
    (hagree : ∀ x, T₁ ≤ x → g x = f x)
    (hratio : Filter.Tendsto (fun x ↦ iteratedDeriv k f x / x ^ (s - (k : ℝ)))
      Filter.atTop (nhds L)) :
    HasKDerivDecay g k := by
  obtain ⟨Tstar, hTstar⟩ :
      ∃ Tstar : ℝ, 1 ≤ Tstar ∧
        ∀ x ≥ Tstar, |iteratedDerivWithin k g (Set.Ici 1) x| ≤ (|L| + 1) * x ^ (s - k : ℝ) := by
    have h_eventually : ∃ Tstar : ℝ, ∀ x ≥ Tstar, |iteratedDeriv k f x| ≤ (|L| + 1) * x ^ (s - k : ℝ) := by
      obtain ⟨Tstar, hTstar⟩ : ∃ Tstar : ℝ, ∀ x ≥ Tstar, |(iteratedDeriv k f x) / x ^ (s - k : ℝ)| ≤ |L| + 1 :=
        Filter.eventually_atTop.mp (hratio.abs.eventually (ge_mem_nhds <| by linarith))
      refine ⟨Max.max Tstar 1, fun x hx ↦ ?_⟩
      have := hTstar x (le_trans (le_max_left _ _) hx)
      rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (by linarith [le_max_right Tstar 1]) _)] at this
      rwa [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith [le_max_right Tstar 1]) _)] at this
    obtain ⟨Tstar, hTstar⟩ := h_eventually
    use max Tstar (max T₁ 1) + 1
    simp only [le_add_iff_nonneg_left, le_sup_iff, zero_le_one, or_true, ge_iff_le, true_and]
    intro x hx
    have hxgt1 : (1 : ℝ) < x := by
      linarith [le_max_left Tstar (max T₁ 1), le_max_right Tstar (max T₁ 1),
        le_max_left T₁ 1, le_max_right T₁ 1]
    have hxgtT₁ : x > T₁ := by
      linarith [le_max_left Tstar (max T₁ 1), le_max_right Tstar (max T₁ 1),
        le_max_left T₁ 1, le_max_right T₁ 1]
    have h_eq : iteratedDerivWithin k g (Set.Ici 1) x = iteratedDeriv k g x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv]
      · exact uniqueDiffOn_Ici _
      · exact (hcd.contDiffAt (Ici_mem_nhds hxgt1)).of_le (by norm_num)
      · grind
    have h_eq_f : iteratedDeriv k g x = iteratedDeriv k f x := by
      apply Filter.EventuallyEq.iteratedDeriv_eq
      filter_upwards [lt_mem_nhds hxgtT₁] with y hy using hagree y hy.le
    rw [h_eq, h_eq_f]
    exact hTstar x (by linarith [le_max_left Tstar (max T₁ 1)])
  obtain ⟨M, hM⟩ :
      ∃ M : ℝ, ∀ x ∈ Set.Icc 1 Tstar, |iteratedDerivWithin k g (Set.Ici 1) x| ≤ M := by
    have h_cont : ContinuousOn (fun x ↦ iteratedDerivWithin k g (Set.Ici 1) x)
        (Set.Icc 1 Tstar) := by
      refine (hcd.continuousOn_iteratedDerivWithin ?_ ?_).mono Set.Icc_subset_Ici_self
      · norm_num
      · exact uniqueDiffOn_Ici _
    exact IsCompact.exists_bound_of_continuousOn (CompactIccSpace.isCompact_Icc) h_cont
  -- Choose `β = k - s > 0`.
  use max (|L| + 1) (M * Tstar ^ ((k : ℝ) - s)), (k : ℝ) - s
  refine ⟨by linarith, ?_⟩
  intro x hx
  by_cases hx' : x ≤ Tstar
  · apply le_trans (hM x ⟨hx, hx'⟩)
    rw [Real.rpow_neg (by linarith)]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hM0 : (0 : ℝ) ≤ M := le_trans (abs_nonneg _) (hM 1 ⟨by norm_num, by linarith⟩)
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) hx' (by linarith)) hM0)
  · exact le_trans (le_trans (hTstar.2 x (le_of_not_ge hx'))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)))
      (by
        ring_nf
        norm_num)

/-- **Reduced analytic core.**  Proved from `real_branches_on_tail` by extending each
branch from its tail `[T₀,∞)` down to `[1,∞)` with `extend_to_Ici_one`, then raising the
common integer threshold above all the (finitely many) per-branch matching points. -/
lemma real_branches_sign_deriv_pos
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j,
          ContDiffOn ℝ (k + 1) (g j) (Set.Ici (1 : ℝ)) ∧
          ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) (g j) (Set.Ici 1) x) ∨
            (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) (g j) (Set.Ici 1) x < 0)) ∧
          Filter.Tendsto (iteratedDerivWithin k (g j) (Set.Ici 1)) Filter.atTop (nhds 0) ∧
          HasKDerivDecay (g j) k) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, k₀, hk₀, htail⟩ := real_branches_on_tail P hP_monic hP_deg hP_no_root
  refine ⟨n, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨T₀, f, hT₀, hpack, hcov⟩ := htail k hk
  have hk2 : 2 ≤ k := le_trans hk₀ hk
  have hT₀R : (1 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀
  have hext : ∀ j, ∃ (T₁ : ℝ) (g : ℝ → ℝ), (T₀ : ℝ) ≤ T₁ ∧
      ContDiffOn ℝ (k + 1) g (Set.Ici (1 : ℝ)) ∧
      ((∀ x ∈ Set.Ioi (1 : ℝ), 0 < iteratedDerivWithin (k + 1) g (Set.Ici 1) x) ∨
        (∀ x ∈ Set.Ioi (1 : ℝ), iteratedDerivWithin (k + 1) g (Set.Ici 1) x < 0)) ∧
      Filter.Tendsto (iteratedDerivWithin k g (Set.Ici 1)) Filter.atTop (nhds 0) ∧
      (∀ x, T₁ ≤ x → g x = f j x) := by
    intro j
    obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact extend_to_Ici_one (f j) k hk2 (T₀ : ℝ) hT₀R hcd hsign htend
  choose T₁ g _hT₁ hcd hsign htend hagree using hext
  obtain ⟨M, hM⟩ := Finite.exists_le T₁
  set N : ℤ := max T₀ ⌈M⌉
  have hT₀N : T₀ ≤ N := le_max_left _ _
  have hNR : ∀ j, T₁ j ≤ (N : ℝ) := by
    intro j
    have h1 : T₁ j ≤ M := hM j
    have h2 : M ≤ (⌈M⌉ : ℝ) := Int.le_ceil M
    have h3 : (⌈M⌉ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right T₀ ⌈M⌉
    linarith
  have hbranch_rate : ∀ j, HasKDerivDecay (g j) k := by
    -- Genuine Puiseux content: a real algebraic branch `g j ~ c·x^s` at infinity has
    -- `k`-th derivative `~ c'·x^{s-k}`, so `|g_j⁽ᵏ⁾(x)| ≤ C₀·x^{-(k-s)}` with `k - s > 0`.
    -- This power-decay is now derived from the leading asymptotic ratio threaded through
    -- `real_branches_on_tail`, via `hasKDerivDecay_of_agree_ratio`.
    intro j
    obtain ⟨-, -, -, sj, Lj, hsj, hratio⟩ := hpack j
    exact hasKDerivDecay_of_agree_ratio (g j) (f j) k sj Lj (T₁ j) hsj (hcd j)
      (hagree j) hratio
  refine ⟨N, g, le_trans hT₀ hT₀N, fun j ↦ ⟨hcd j, hsign j, htend j, hbranch_rate j⟩, ?_⟩
  intro t htN y hy
  obtain ⟨j, hj⟩ := hcov t (le_trans hT₀N htN) y hy
  refine ⟨j, ?_⟩
  have htR : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast htN
  rw [hagree j (t : ℝ) (le_trans (hNR j) htR), hj]

/-- **Full `+∞` branch package (assembled glue).**

Upgrades `real_branches_sign_deriv_pos` to the strictly-monotone-decaying `k`-th
derivative package (for every `k ≥ k₀`, with the per-`k` threshold and branch family)
via `analytic_package_of_kSucc_deriv`. -/
lemma branch_data_pos
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k₀ : ℕ),
      2 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (T₀ : ℤ) (g : Fin n → ℝ → ℝ),
        1 ≤ T₀ ∧
        (∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ))) ∧
        (∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
            StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1)) ∧
        (∀ j, HasKDerivDecay (g j) k) ∧
        (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
            ∃ j, g j (t : ℝ) = (y : ℝ)) := by
  obtain ⟨n, k₀, hk₀, hcore⟩ :=
    real_branches_sign_deriv_pos P hP_monic hP_deg hP_no_root
  refine ⟨n, k₀, hk₀, ?_⟩
  intro k hk
  obtain ⟨T₀, g, hT₀, hpack, hcov⟩ := hcore k hk
  have hk2 : 2 ≤ k := le_trans hk₀ hk
  refine ⟨T₀, g, hT₀, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, hcov⟩
  · obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact (analytic_package_of_kSucc_deriv (g j) k hk2 hcd hsign htend).1
  · obtain ⟨hcd, hsign, htend, _⟩ := hpack j
    exact (analytic_package_of_kSucc_deriv (g j) k hk2 hcd hsign htend).2.1
  · obtain ⟨hcd, hsign, htend, hrate⟩ := hpack j
    exact hrate

/-- **Existence of the real algebraic branches at infinity (deep analytic input).** -/
lemma large_root_branch_data
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n k : ℕ) (T₀ : ℤ) (g h : Fin n → ℝ → ℝ),
      2 ≤ k ∧ 1 ≤ T₀ ∧
      (∀ j, ContDiffOn ℝ k (g j) (Set.Ici (1 : ℝ))) ∧
      (∀ j, StrictMonoOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1) ∨
          StrictAntiOn (iteratedDerivWithin k (g j) (Set.Ici 1)) (Set.Ici 1)) ∧
      (∀ j, HasKDerivDecay (g j) k) ∧
      (∀ j, ContDiffOn ℝ k (h j) (Set.Ici (1 : ℝ))) ∧
      (∀ j, StrictMonoOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1) ∨
          StrictAntiOn (iteratedDerivWithin k (h j) (Set.Ici 1)) (Set.Ici 1)) ∧
      (∀ j, HasKDerivDecay (h j) k) ∧
      (∀ t : ℤ, T₀ ≤ t → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, g j (t : ℝ) = (y : ℝ)) ∧
      (∀ t : ℤ, t ≤ -T₀ → ∀ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y →
          ∃ j, h j (-(t : ℝ)) = (y : ℝ)) := by
  -- `+∞` branches of `P` (the `g`'s) and of `reflectT P` (the `h`'s).
  obtain ⟨n1, k1, hk1, hgcore⟩ :=
    branch_data_pos P hP_monic hP_deg hP_no_root
  obtain ⟨n2, k2, hk2, hhcore⟩ :=
    branch_data_pos (reflectT P) (reflectT_monic hP_monic)
      (by rw [reflectT_natDegree]
          exact hP_deg) (reflectT_no_root hP_no_root)
  -- Common derivative order; instantiate both families at it.
  have hkmax : 2 ≤ max k1 k2 := le_trans hk1 (le_max_left _ _)
  obtain ⟨T1, g, hT1, hg_cd, hg_mono, hg_rate, hgcov⟩ := hgcore (max k1 k2) (le_max_left _ _)
  obtain ⟨T2, h0, hT2, hh_cd, hh_mono, hh_rate, hhcov⟩ := hhcore (max k1 k2) (le_max_right _ _)
  -- Common threshold, padded family size.
  refine ⟨n1 + n2, max k1 k2, max T1 T2,
    Fin.append g (fun _ ↦ dummyBranch),
    Fin.append (fun _ : Fin n1 ↦ dummyBranch) h0,
    hkmax, le_trans hT1 (le_max_left _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `g`-family: smoothness
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_cd j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).1
  · -- `g`-family: monotone/antitone `k`-th derivative
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_mono j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).2.1
  · -- `g`-family: `k`-th derivative decay rate
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact hg_rate j
    · rw [Fin.append_right]
      exact (dummyBranch_package _ hkmax).2.2.2
  · -- `h`-family: smoothness
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).1
    · rw [Fin.append_right]
      exact hh_cd j
  · -- `h`-family: monotone/antitone `k`-th derivative
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).2.1
    · rw [Fin.append_right]
      exact hh_mono j
  · -- `h`-family: `k`-th derivative decay rate
    intro J
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) J
    · rw [Fin.append_left]
      exact (dummyBranch_package _ hkmax).2.2.2
    · rw [Fin.append_right]
      exact hh_rate j
  · -- positive-`t` covering: use the `g`-branches
    intro t ht y hy
    obtain ⟨j, hj⟩ := hgcov t (le_trans (le_max_left _ _) ht) y hy
    refine ⟨Fin.castAdd n2 j, ?_⟩
    rw [Fin.append_left]
    exact hj
  · -- negative-`t` covering: use the `h`-branches of `reflectT P`
    intro t ht y hy
    have hs : ((reflectT P).map (Polynomial.evalRingHom (-t))).IsRoot y := by
      have h := reflectT_evalRingHom P (-t)
      rw [neg_neg] at h
      rw [Polynomial.IsRoot, h]
      exact hy
    have hts : T2 ≤ -t := le_trans (le_max_right _ _) (by linarith [ht] : max T1 T2 ≤ -t)
    obtain ⟨j, hj⟩ := hhcov (-t) hts y hs
    refine ⟨Fin.natAdd n1 j, ?_⟩
    rw [Fin.append_right]
    have : ((-t : ℤ) : ℝ) = -(t : ℝ) := by
      push_cast
      ring
    rw [this] at hj
    exact hj


end KLOS.HilbertQ

end
