module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Uniqueness of exponential polynomials (BLUEPRINT-CS.md, N0.6)

If `Σ_j a_j α_j^n = Σ_k b_k β_k^n` for all `n ≥ 1` (finite families in `ℂ`), then for every `λ ≠ 0`
the total weights agree: `Σ_{α_j = λ} a_j = Σ_{β_k = λ} b_k`. Used to read off "virtual Betti
numbers" from point counts over all extensions `𝔽_{p^n}` (node PE).
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

/-- **Exponential-polynomial uniqueness.** Proof: the sequences `n ↦ λ^n` (`n ≥ 1`) for distinct
nonzero `λ` are
linearly independent (Vandermonde, `Matrix.det_vandermonde`); group the terms by value. -/
theorem sum_mul_pow_eq_sum_fiber {ι : Type*} [Fintype ι] (a g : ι → ℂ) (T : Finset ℂ)
    (hT : ∀ j, g j ≠ 0 → g j ∈ T) (hT0 : (0 : ℂ) ∉ T) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j, a j * g j ^ n =
      ∑ v ∈ T, (∑ j ∈ Finset.univ.filter (fun j => g j = v), a j) * v ^ n := by
  classical
  have h1 : ∑ j, a j * g j ^ n =
      ∑ j ∈ Finset.univ.filter (fun j => g j ≠ 0), a j * g j ^ n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : g j = 0
    · simp [h, zero_pow (by omega : n ≠ 0)]
    · simp [h]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun j => g j ≠ 0))
    (t := T) (g := g) (fun j hj => hT j (Finset.mem_filter.1 hj).2)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv0 : v ≠ 0 := fun h => hT0 (h ▸ hv)
  rw [Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun j hj => ?_
  · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩; exact h'
    · intro h; exact ⟨h ▸ hv0, h⟩
  · rw [(Finset.mem_filter.1 hj).2]

theorem expPoly_coeff_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (a α : ι → ℂ) (b β : κ → ℂ)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ j, a j * α j ^ n = ∑ k, b k * β k ^ n) (lam : ℂ) (hlam : lam ≠ 0) :
    ∑ j ∈ Finset.univ.filter (fun j => α j = lam), a j =
      ∑ k ∈ Finset.univ.filter (fun k => β k = lam), b k := by
  classical
  set T : Finset ℂ := (Finset.univ.image α ∪ Finset.univ.image β).filter (· ≠ 0) with hTdef
  have hT0 : (0 : ℂ) ∉ T := by simp [hTdef]
  have hTα : ∀ j, α j ≠ 0 → α j ∈ T := fun j hj => by simp [hTdef, hj]
  have hTβ : ∀ k, β k ≠ 0 → β k ∈ T := fun k hj => by simp [hTdef, hj]
  set c : ℂ → ℂ := fun v => (∑ j ∈ Finset.univ.filter (fun j => α j = v), a j) -
    ∑ k ∈ Finset.univ.filter (fun k => β k = v), b k with hc
  by_cases hlT : lam ∈ T
  swap
  · have e1 : Finset.univ.filter (fun j => α j = lam) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hj; exact hlT (hj ▸ hTα j (hj ▸ hlam))
    have e2 : Finset.univ.filter (fun k => β k = lam) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hj; exact hlT (hj ▸ hTβ j (hj ▸ hlam))
    rw [e1, e2]; simp
  have key : ∀ n : ℕ, 1 ≤ n → ∑ v ∈ T, c v * v ^ n = 0 := by
    intro n hn
    have := h n hn
    rw [sum_mul_pow_eq_sum_fiber a α T hTα hT0 hn,
      sum_mul_pow_eq_sum_fiber b β T hTβ hT0 hn] at this
    simp only [hc, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  let e := T.equivFin
  have hinj : Function.Injective (fun i : Fin T.card => ((e.symm i : T) : ℂ)) :=
    fun x y hxy => e.symm.injective (Subtype.ext hxy)
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun i : Fin T.card =>
    ((e.symm i : T) : ℂ)) (v := fun i => c ((e.symm i : T) : ℂ) * ((e.symm i : T) : ℂ)) hinj
    (by
      intro i
      have := key (i + 1) (by omega)
      rw [← Finset.sum_coe_sort T] at this
      rw [← this]
      refine Fintype.sum_equiv e.symm _ _ fun j => ?_
      simp only [pow_succ]; ring)
  have h2 := congrFun this (e ⟨lam, hlT⟩)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h2
  have := (mul_eq_zero.1 h2).resolve_right hlam
  exact sub_eq_zero.1 this

end DirichletWeylBound.CharSum
