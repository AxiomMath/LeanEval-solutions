module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Jordan's theorem: roots of unity near `1`

* `exists_eps`: for every `d` there is `ε ∈ (0, 1/4]` such that no root of unity `μ ≠ 1` of
  order `≤ d` satisfies `‖μ - 1‖ ≤ 2 ε²`.
* `pow_eq_one_of_mul_eq_smul_mul`: if `a b = μ b a` for linear automorphisms of an `n`-dimensional
  space then `μ ^ n = 1`.

Blueprint node: T1, input `Jordan` (`BLUEPRINT.md`, section "NS and the T1 overlay"); used by `Quasirandom.lean`.

Reference: C. Jordan, *Mémoire sur les équations différentielles linéaires à intégrale algébrique*, J. reine angew. Math. 84 (1878); Curtis–Reiner, *Representation theory of finite groups and associative algebras*, §36; our own development, no external source copied.
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.Jordan

/-- Roots of unity of order at most `d` other than `1` stay a definite distance from `1`. -/
lemma exists_eps (d : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ d → ∀ μ : ℂ, μ ^ n = 1 → ‖μ - 1‖ ≤ 2 * ε ^ 2 → μ = 1 := by
  classical
  let T : Finset ℂ := ((Finset.range (d + 1)).biUnion fun n => (Polynomial.nthRoots n (1 : ℂ)).toFinset).erase 1
  have hT : ∀ μ : ℂ, (∃ n : ℕ, 1 ≤ n ∧ n ≤ d ∧ μ ^ n = 1) → μ ≠ 1 → μ ∈ T := by
    rintro μ ⟨n, hn1, hnd, h⟩ hne
    refine Finset.mem_erase.2 ⟨hne, Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (by omega), ?_⟩⟩
    simp [Polynomial.mem_nthRoots (by omega : 0 < n), h]
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1 / 4, by norm_num, le_rfl, fun n hn hd μ hμ _ => ?_⟩
    by_contra hne
    have := hT μ ⟨n, hn, hd, hμ⟩ hne
    simp [h] at this
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image T (fun μ => ‖μ - 1‖) h
    have hδ : 0 < ‖m - 1‖ := by
      have := (Finset.mem_erase.1 hm).1
      exact norm_pos_iff.2 (sub_ne_zero.2 this)
    refine ⟨min (1 / 4) (‖m - 1‖ / 4), by positivity, min_le_left _ _, fun n hn hd μ hμ hle => ?_⟩
    by_contra hne
    have h1 := hmin μ (hT μ ⟨n, hn, hd, hμ⟩ hne)
    set ε := min (1 / 4 : ℝ) (‖m - 1‖ / 4)
    have e1 : ε ≤ 1 / 4 := min_le_left _ _
    have e2 : ε ≤ ‖m - 1‖ / 4 := min_le_right _ _
    have e0 : 0 < ε := by positivity
    nlinarith

/-- If `a b = μ • (b a)` for `a, b` automorphisms of an `n`-dimensional space then `μ ^ n = 1`. -/
lemma pow_eq_one_of_mul_eq_smul_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a b : V ≃ₗ[ℂ] V) (μ : ℂ)
    (h : ∀ v, a (b v) = μ • b (a v)) : μ ^ Module.finrank ℂ V = 1 := by
  have h1 : (a : V →ₗ[ℂ] V) ∘ₗ (b : V →ₗ[ℂ] V) = μ • ((b : V →ₗ[ℂ] V) ∘ₗ (a : V →ₗ[ℂ] V)) := by
    ext v; simpa using h v
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h2
  have ha : LinearMap.det (a : V →ₗ[ℂ] V) ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  have hb : LinearMap.det (b : V →ₗ[ℂ] V) ≠ 0 := by
    rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
  have : (μ ^ Module.finrank ℂ V - 1) * (LinearMap.det (a : V →ₗ[ℂ] V) * LinearMap.det (b : V →ₗ[ℂ] V)) = 0 := by
    linear_combination (-1 : ℂ) * h2
  rcases mul_eq_zero.1 this with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd h3 (mul_ne_zero ha hb)

end NikolovSegal.KeyThm.T1.Jordan
