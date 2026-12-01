module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Heis

/-!
# The embedding `UH σ ι → UO σ ι` and the stabiliser of the anisotropic vector (node `lfUO-embed`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `h ↦ diag(h, 1)` -/
@[expose] noncomputable def eps (σ : F ≃+* F) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    UH σ ι →* UO σ ι where
  toFun h := mkUO σ (fromBlocks (UH.mat h) 0 0 1) (by
      have := UH.cj_J_mul h
      simp only [cj_fromBlocks, GramO, cj_zero, cj_one, fromBlocks_multiply, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, this])
    (by rw [Matrix.det_fromBlocks_zero₂₁, UH.det_mat]; simp)
  map_one' := by
    apply UO.ext_mat
    simp [mkUO_mat, UH.mat_one, UO.mat_one, fromBlocks_one]
  map_mul' g h := by
    apply UO.ext_mat
    simp [mkUO_mat, UO.mat_mul, UH.mat_mul, fromBlocks_multiply]

theorem eps_mat (h : UH σ ι) : UO.mat (eps σ ι h) = fromBlocks (UH.mat h) 0 0 1 := rfl

theorem eps_injective : Function.Injective (eps σ ι) := by
  intro g h e
  apply UH.ext_mat
  have := congrArg UO.mat e
  rw [eps_mat, eps_mat] at this
  exact (fromBlocks_inj.1 this).1

/-- coordinates of a vector in `XO ι` -/
@[expose] def cvec (F : Type*) [Field F] (ι : Type*) [Fintype ι] [DecidableEq ι] : XO ι → F :=
  Pi.single (Sum.inr ()) 1

/-- the elements fixing `c` come from `UH` -/
theorem stab_eq_eps (g : UO σ ι) (hg : UO.mat g *ᵥ cvec F ι = cvec F ι) :
    ∃ h : UH σ ι, g = eps σ ι h := by
  set M := UO.mat g with hM
  have hcol : ∀ a, M a (Sum.inr ()) = if a = Sum.inr () then 1 else 0 := fun a => by
    have := congrFun hg a
    simpa [Matrix.mulVec, dotProduct, cvec, Pi.single_apply, eq_comm] using this
  have hG := g.2.1
  change cj σ M * GramO F ι * M = GramO F ι at hG
  have hrow : ∀ j : ι ⊕ ι, M (Sum.inr ()) (Sum.inl j) = 0 := fun j => by
    have := congrFun (congrFun hG (Sum.inr ())) (Sum.inl j)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, cj_apply, hcol] at this
    simpa [GramO, Fintype.sum_sum_type, J, fromBlocks, Matrix.of_apply, Matrix.one_apply] using this
  have hM' : M = fromBlocks M.toBlocks₁₁ 0 0 1 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [hcol, hrow, Matrix.toBlocks₁₁, fromBlocks]
  have h1 : cj σ M.toBlocks₁₁ * J * M.toBlocks₁₁ = J := by
    rw [hM'] at hG
    simp only [cj_fromBlocks, GramO, cj_zero, cj_one, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at hG
    exact (fromBlocks_inj.1 hG).1
  have h2 : M.toBlocks₁₁.det = 1 := by
    have := g.2.2
    change M.det = 1 at this
    rw [hM', Matrix.det_fromBlocks_zero₂₁] at this
    simpa using this
  refine ⟨mkUH σ M.toBlocks₁₁ h1 h2, ?_⟩
  apply UO.ext_mat
  rw [eps_mat, mkUH_mat]
  exact hM'


end NikolovSegal.Quasisimple.LargeField.UO
