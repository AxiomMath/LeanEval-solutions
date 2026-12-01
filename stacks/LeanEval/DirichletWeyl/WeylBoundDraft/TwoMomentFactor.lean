module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TwoMomentFactor

/-- A linear functional annihilating the kernel of two moments factors through those moments.
No surjectivity or bump-matrix assumption is required. -/
theorem factor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] (ℝ × ℝ)) (L : V →ₗ[ℝ] ℂ) (h : T.ker ≤ L.ker) :
    ∃ A B : ℂ, ∀ v, L v = (T v).1 • A + (T v).2 • B := by
  let Q : T.range →ₗ[ℝ] ℂ :=
    (T.ker.liftQ L h).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G,hG⟩ := Q.exists_extend
  have he (v : V) : G (T v) = L v := by
    have e := congrArg (fun F : T.range →ₗ[ℝ] ℂ => F ⟨T v, T.mem_range_self v⟩) hG
    change G (T v) = (T.ker.liftQ L h) (T.quotKerEquivRange.symm ⟨T v, _⟩) at e
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at e
    exact e
  refine ⟨G (1,0),G (0,1),fun v => ?_⟩
  rw [← he v]
  have hd : T v = (T v).1 • (1,0) + (T v).2 • (0,1) := by
    ext <;> simp
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul]

end DirichletWeylBound.TwoMomentFactor
