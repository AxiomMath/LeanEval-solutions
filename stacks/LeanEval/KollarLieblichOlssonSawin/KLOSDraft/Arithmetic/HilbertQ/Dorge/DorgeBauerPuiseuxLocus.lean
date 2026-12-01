/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), part of file InverseGalois/Hilbert/Analytic/DorgeBauerPuiseux.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerPuiseuxBranches

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section

namespace KLOS.HilbertQ

/-!
# Dörge–Bauer: sublinear integer root locus

Finite branch cover of the large-root locus and the sublinear bounds `int_root_locus_large_sublinear`, `int_root_locus_sublinear`. -/

open _root_.Polynomial ResolventConstruction

/-
**Finite branch cover of the large-root locus (analytic core, assembled).**

For `P ∈ ℤ[T][Y]` monic in `Y` of `Y`-degree `n ≥ 2` with no root in `ℚ(T)`, the
large-root locus `{t ∈ [-N, N] : ∃ y ∈ ℤ, N < y² ∧ P(t, y) = 0}` is covered, for every
`N`, by finitely many per-branch loci `T 0 N, …`, each of which is finite and grows
sublinearly. -/
lemma int_root_locus_large_cover
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (n : ℕ) (T : Fin n → ℕ → Set ℤ),
      (∀ N : ℕ,
        ({t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
          Set.Icc (-(N : ℤ)) (N : ℤ)) ⊆ ⋃ j, T j N) ∧
      (∀ (j : Fin n) (N : ℕ), (T j N).Finite) ∧
      (∀ j : Fin n, ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
          (Set.ncard (T j N) : ℝ) ≤ C * (N : ℝ) ^ α) := by
  obtain ⟨n, k, T₀, g, h, hk, hT₀, hg_cd, hg_mono, hg_rate, hh_cd, hh_mono, hh_rate,
      hcov_pos, hcov_neg⟩ := large_root_branch_data P hP_monic hP_deg hP_no_root
  obtain ⟨hAfin, hAsub⟩ := pos_branches_cover_sublinear n k hk g hg_cd hg_mono hg_rate
  obtain ⟨hBfin, hBsub⟩ := neg_branches_cover_sublinear n k hk h hh_cd hh_mono hh_rate
  set S : ℕ → Set ℤ := fun N ↦
    {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)
  set A : ℕ → Set ℤ := fun N ↦ posBranchesUnion n g N
  set B : ℕ → Set ℤ := fun N ↦ negBranchesUnion n h N
  set D : ℕ → Set ℤ := fun N ↦ S N ∩ Set.Icc (-(T₀ - 1 : ℤ)) (T₀ - 1 : ℤ)
  have hDfin : ∀ N, (D N).Finite := by
    exact fun N ↦ Set.Finite.subset (Set.finite_Icc _ _) fun x hx ↦ hx.2
  have hDsub : ∃ C α : ℝ, 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
    (Set.ncard (D N) : ℝ) ≤ C * (N : ℝ) ^ α := by
      apply ncard_inter_Icc_sublinear (-(T₀ - 1)) (T₀ - 1) D (fun N ↦ Set.inter_subset_right)
  have hcov : ∀ N, S N ⊆ A N ∪ B N ∪ D N := by
    intro N t ht
    rcases ht with ⟨⟨y, hy₁, hy₂⟩, ht₁, ht₂⟩
    by_cases h : t ≤ -T₀ <;> by_cases h' : t ≥ T₀ <;> simp_all
    · linarith
    · refine Or.inl <| Or.inr <| Set.mem_iUnion.mpr ?_
      obtain ⟨j, hj⟩ := hcov_neg t h y hy₂
      have hnt1 : (1 : ℝ) ≤ -t := by
        have : (1 : ℤ) ≤ -t := by linarith
        exact_mod_cast this
      have hntN : (-t : ℝ) ≤ N := by
        have : -t ≤ (N : ℤ) := by linarith
        exact_mod_cast this
      exact ⟨j, Set.mem_setOf.mpr ⟨by linarith, by linarith, ⟨y, hj⟩⟩⟩
    · obtain ⟨j, hj⟩ := hcov_pos t h' y hy₂
      refine Or.inl <| Or.inl <| Set.mem_iUnion.mpr ⟨j, ⟨?_, by norm_cast, ⟨y, hj⟩⟩⟩
      norm_cast
      linarith
    · exact Or.inr ⟨⟨⟨y, hy₁, hy₂⟩, ht₁, ht₂⟩, ⟨by linarith, by linarith⟩⟩
  exact three_cover S A B D hcov hAfin hBfin hDfin hAsub hBsub hDsub

/-- **Large-root part (the analytic core).** For `P ∈ ℤ[T][Y]` monic in `Y` of `Y`-degree
`≥ 2` with no root in `ℚ(T)`, the number of integers `t ∈ [-N, N]` for which `P(t, Y)` has
an *integer* root `y` with `y² > N` (equivalently `|y| > √N`, the "large" roots) is
`O(N^α)` for some `α < 1`. -/
lemma int_root_locus_large_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧
          (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
  -- Assemble the per-branch sublinear estimates supplied by the finite branch cover.
  obtain ⟨n, T, hcover, hTfin, hsub⟩ :=
    int_root_locus_large_cover P hP_monic hP_deg hP_no_root
  exact sublinear_finite_cover
    (fun N ↦ {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧
        (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩ Set.Icc (-(N : ℤ)) (N : ℤ))
    T hcover hTfin hsub

/-- **Sparsity of integer points on a curve (the elementary analytic core).**

For an integer polynomial `P ∈ ℤ[T][Y]` monic in `Y` of `Y`-degree `≥ 2` that has *no
root* in the rational function field `ℚ(T) = Frac(ℚ[T])`, the set of integers `t` for which
the specialization `P(t, Y)` has an *integer* root grows sublinearly in `[-N, N]`:
there are constants `C > 0` and `0 ≤ α < 1` with
`#{t ∈ [-N, N] : ∃ y ∈ ℤ, P(t, y) = 0} ≤ C · N^α`.

The proof splits the integer roots by size: the *small* roots (`y² ≤ N`) are handled by the
elementary `int_root_locus_small_sublinear` (`O(N^{1/2})`), and the *large* roots (`y² > N`)
by `int_root_locus_large_sublinear`, the substantial analytic input behind the Dörge (1927)
proof of Hilbert's Irreducibility Theorem. See Serre, *Topics in Galois Theory*, Ch. 3. -/
lemma int_root_locus_sublinear
    (P : Polynomial (Polynomial ℤ))
    (hP_monic : P.Monic) (hP_deg : 2 ≤ P.natDegree)
    (hP_no_root : ∀ a : FractionRing (Polynomial ℚ), ¬ (P.map toRatFunc).IsRoot a) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ 0 ≤ α ∧ α < 1 ∧ ∀ N : ℕ, 0 < N →
      (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ C * (N : ℝ) ^ α := by
  obtain ⟨Cs, hCs, hsmall⟩ := int_root_locus_small_sublinear P hP_no_root
  obtain ⟨Cl, αl, hCl, hαl, hαl', hlarge⟩ :=
    int_root_locus_large_sublinear P hP_monic hP_deg hP_no_root
  refine ⟨Cs + Cl, max (1/2) αl, by positivity, le_trans (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) hαl', ?_⟩
  intro N hN
  set A := {t : ℤ | ∃ y : ℤ, y ^ 2 ≤ (N : ℤ) ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ) with hA
  set B := {t : ℤ | ∃ y : ℤ, (N : ℤ) < y ^ 2 ∧ (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ) with hB
  have hsub : ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)) ⊆ A ∪ B := by
    rintro t ⟨⟨y, hy⟩, ht⟩
    rcases le_or_gt (y ^ 2) (N : ℤ) with h | h
    · exact Or.inl ⟨⟨y, h, hy⟩, ht⟩
    · exact Or.inr ⟨⟨y, h, hy⟩, ht⟩
  have hAfin : A.Finite := (Set.finite_Icc _ _).inter_of_right _
  have hBfin : B.Finite := (Set.finite_Icc _ _).inter_of_right _
  have hcard : (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
      Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ) ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := by
    have h1 : Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hsub (hAfin.union hBfin)
    have h2 : (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    exact_mod_cast le_trans h1 h2
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  calc (Set.ncard ({t : ℤ | ∃ y : ℤ, (P.map (Polynomial.evalRingHom t)).IsRoot y} ∩
        Set.Icc (-(N : ℤ)) (N : ℤ)) : ℝ)
      ≤ (A.ncard : ℝ) + (B.ncard : ℝ) := hcard
    _ ≤ Cs * (N:ℝ) ^ (1/2:ℝ) + Cl * (N:ℝ) ^ αl := add_le_add (hsmall N hN) (hlarge N hN)
    _ ≤ Cs * (N:ℝ) ^ (max (1/2) αl) + Cl * (N:ℝ) ^ (max (1/2) αl) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)) hCs.le
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)) hCl.le
    _ = (Cs + Cl) * (N:ℝ) ^ (max (1/2) αl) := by ring

end KLOS.HilbertQ

end
