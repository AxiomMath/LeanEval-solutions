module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FiniteMatrixSubmoduleDecomposition

/-- A finite matrix whose columns and rows lie in prescribed subspaces is a finite sum
of tensor rows lying in those same subspaces. No rank or independence hypothesis is needed. -/
theorem exists_tensor {𝕜 α β : Type*} [Field 𝕜] [Fintype α]
    (U : Submodule 𝕜 (α → 𝕜)) (V : Submodule 𝕜 (β → 𝕜)) (K : α → β → 𝕜)
    (hU : ∀ b, (fun a => K a b) ∈ U) (hV : ∀ a, K a ∈ V) :
    ∃ (A : α → U) (B : α → V), ∀ a b,
      K a b = ∑ i : α, (A i : α → 𝕜) a * (B i : β → 𝕜) b := by
  classical
  obtain ⟨P,hP⟩ := (LinearMap.id : U →ₗ[𝕜] U).exists_extend
  let A : α → U := fun i => P (Pi.single i 1)
  let B : α → V := fun i => ⟨K i,hV i⟩
  refine ⟨A,B,?_⟩
  intro a b
  have hfix : P (fun a => K a b) = (⟨fun a => K a b,hU b⟩ : U) := by
    exact LinearMap.congr_fun hP ⟨fun a => K a b,hU b⟩
  have hs : (∑ i : α, K i b • (Pi.single i 1 : α → 𝕜)) = fun a => K a b := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp
  calc
    K a b = ((P (fun a => K a b) : U) : α → 𝕜) a := by rw [hfix]
    _ = _ := by
      rw [← hs, map_sum]
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, A, B]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

end DirichletWeylBound.FiniteMatrixSubmoduleDecomposition
