module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Bruhat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Radical
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Levi

/-!
# Even-dimensional `SU`: every element is a product of 32 commutators (node `wSU-main`)

`g = ℓ u(S₁) l(T) u(S₂)`: `26 + 2 + 2 + 2`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isCommProd_UH (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (g : UH σ ι) :
    Width.IsCommProd 32 g := by
  obtain ⟨a, h, S₁, T, S₂, rfl⟩ := bruhat hσ g
  have h1 := levi_isCommProd hσ hcard a h
  have h2 := uPl_isCommProd_two hσ (by omega) S₁
  have h3 := lMi_isCommProd_two hσ (by omega) T
  have h4 := uPl_isCommProd_two hσ (by omega) S₂
  exact ((h1.mul h2).mul h3).mul h4

end NikolovSegal.Quasisimple.Width.SU
