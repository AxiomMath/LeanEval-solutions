module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option maxSynthPendingDepth 3

/-!
# A linear-algebra lemma: a nonzero linear family of vectors is generically nonzero
-/

@[expose] public noncomputable section

open MvPolynomial

namespace KLOS.Link.SLE.Gen

/-- If `v₀ ≠ 0` or some `vᵢ ≠ 0`, then `v₀ + Σ aᵢ vᵢ ≠ 0` off the zero set of a nonzero polynomial
in `a`. -/
theorem exists_poly_ne_zero_of_family {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}
    (v₀ : V) (v : Fin n → V) (h : v₀ ≠ 0 ∨ ∃ i, v i ≠ 0) :
    ∃ g : MvPolynomial (Fin n) k, g ≠ 0 ∧
      ∀ a : Fin n → k, eval a g ≠ 0 → v₀ + ∑ i, a i • v i ≠ 0 := by
  classical
  -- a point `a₀` at which the vector is nonzero
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin n → k, v₀ + ∑ i, a₀ i • v i ≠ 0 := by
    rcases h with h | ⟨i, hi⟩
    · exact ⟨0, by simpa using h⟩
    · by_cases h0 : v₀ = 0
      · refine ⟨Pi.single i 1, ?_⟩
        simpa [h0, Pi.single_apply, Finset.sum_ite_eq'] using hi
      · exact ⟨0, by simpa using h0⟩
  obtain ⟨l, hl, -⟩ := Submodule.exists_le_ker_of_notMem (K := k) (p := (⊥ : Submodule k V))
    (v := v₀ + ∑ i, a₀ i • v i) (by simpa using ha₀)
  let g : MvPolynomial (Fin n) k := C (l v₀) + ∑ i, C (l (v i)) * X i
  have hg : ∀ a : Fin n → k, eval a g = l (v₀ + ∑ i, a i • v i) := by
    intro a
    simp only [g, map_add, eval_C, map_sum, map_mul, eval_X, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  refine ⟨g, ?_, fun a ha hz => ha ?_⟩
  · intro h0
    apply hl
    rw [← hg, h0]; simp
  · rw [hg, hz, map_zero]

end KLOS.Link.SLE.Gen

end
