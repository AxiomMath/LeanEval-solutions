module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Injectivity of `f - 1` on a span from a matrix with a left inverse (exceptional residue, T-act)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

theorem fixed_eq_zero_of_leftInverse {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (E : ι → V) (hE : LinearIndependent K E) (f : V →ₗ[K] V)
    (M L : Matrix ι ι K) (hf : ∀ α, f (E α) = ∑ β, M β α • E β) (hL : L * (M - 1) = 1) :
    ∀ A ∈ Submodule.span K (Set.range E), f A = A → A = 0 := by
  intro A hA hfA
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hA
  have h1 : f (∑ α, c α • E α) = ∑ β, (M.mulVec c) β • E β := by
    simp only [map_sum, map_smul, hf, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [mul_comm]
  rw [h1] at hfA
  have h2 : ∑ β, ((M - 1).mulVec c) β • E β = 0 := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [hfA, sub_self]
  have h3 := Fintype.linearIndependent_iff.1 hE _ h2
  have h4 : (M - 1).mulVec c = 0 := funext h3
  have h5 : c = 0 := by
    have := congrArg (L.mulVec) h4
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  simp [h5]

end CFSG.LeanEval.Ore.ExcResidue
