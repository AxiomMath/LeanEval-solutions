module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

set_option maxSynthPendingDepth 3

/-!
# A generating set of a field contains `trdeg` algebraically independent elements
-/

@[expose] public noncomputable section

open Cardinal

universe u

namespace KLOS.Gen

theorem exists_algebraicIndependent_of_frac {k K : Type u} [Field k] [Field K] [Algebra k K]
    (S : Set K)
    (hS : ∀ a : K, ∃ u ∈ Algebra.adjoin k S, ∃ v ∈ Algebra.adjoin k S, v ≠ 0 ∧ a * v = u)
    (r : ℕ) (hr : (r : Cardinal) ≤ Algebra.trdeg k K) :
    ∃ e : Fin r → K, (∀ a, e a ∈ S) ∧ AlgebraicIndependent k e := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k S) K := ⟨fun a => by
    obtain ⟨u, hu, v, hv, hv0, huv⟩ := hS a
    refine ⟨Polynomial.C (⟨v, hv⟩ : Algebra.adjoin k S) * Polynomial.X -
      Polynomial.C (⟨u, hu⟩ : Algebra.adjoin k S), ?_, ?_⟩
    · intro h
      have := congrArg (fun p => p.coeff 1) h
      simp at this
      exact hv0 (by simpa using congrArg Subtype.val this)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show v * a - u = 0
      rw [mul_comm, huv, sub_self]⟩
  obtain ⟨T, hTS, hT⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have hcard : (r : Cardinal) ≤ Cardinal.mk T := by
    rw [hT.cardinalMk_eq_trdeg]; exact hr
  obtain ⟨e⟩ : Nonempty (Fin r ↪ T) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hcard
  exact ⟨fun a => (e a : K), fun a => hTS (e a).2,
    hT.1.comp e e.injective⟩

end KLOS.Gen

end
