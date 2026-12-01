module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelL

set_option maxSynthPendingDepth 3

/-!
# C-c.2, step 1: the family `Q = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*(M⁻¹ ⊗ N)` on `B × B` (Mumford §8 App. 1)

`Q = Λ(M) ⊗ p₂^*N` with `Λ(M) = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*M⁻¹` (`Poincare.exists_lambda`).  We compute
the classes of its restrictions to the slices `{x} × B` and `B × {y}` for rational points, and
show those are translation invariant (theorem of the square).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- The line bundle `Q = Λ(M) ⊗ p₂^*N` on `B × B`, with the class of every pullback computed. -/
theorem exists_lineBundle_family (B : Ob L) [GrpObj B] (M N : LineBundle B) :
    ∃ Q : LineBundle (B ⊗ B), ∀ {S : Ob L} (φ : S ⟶ B ⊗ B),
      Q.pbClass φ = Poincare.lam M.M M.inv φ + N.pbClass (φ ≫ snd B B) := by
  obtain ⟨Λ, hΛ, hlam⟩ := Poincare.exists_lambda M.M M.inv (A := B)
  have h₂ := Stacks.Groupoids.isInvertible_pullbackOver (snd B B) N.M N.inv
  refine ⟨⟨Stacks.SheafOfModules.schemeTensor (B ⊗ B).left Λ
      (Stacks.Groupoids.pullbackOver (snd B B) N.M),
    Stacks.SheafOfModules.isInvertible_schemeTensor _ _ _ hΛ h₂⟩, ?_⟩
  intro S φ
  show Stacks.SheafOfModules.pullbackPicardClass φ.left _ _ = _
  rw [Stacks.SheafOfModules.pullbackPicardClass_schemeTensor φ.left _ _ hΛ h₂, hlam]
  congr 1
  exact (Stacks.SheafOfModules.pullbackPicardClass_comp φ.left (snd B B).left N.M N.inv h₂).symm

end KLOS.AV

end
