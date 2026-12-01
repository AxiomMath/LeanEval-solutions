module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Levi
public import CFSG.LieType.Universal.Unitary.Comparison

/-!
# Odd-dimensional `SU`: every element is a product of 43 commutators (node `wSU-odd-main`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isCommProd_UHo (hσ : IsUnitaryInvolution σ) (hcard : 3 ≤ Fintype.card ι) (g : UHo σ ι) :
    Width.IsCommProd 43 g := by
  obtain ⟨a, v₁, S₁, h₁, y, T, hT, v₂, S₂, h₂, rfl⟩ := bruhat_odd hσ g
  have h0 := leviO_isCommProd hσ hcard a
  have h1 := rho_isCommProd_three hσ (by omega) v₁ S₁ h₁
  have h2 := lam_isCommProd_three hσ (by omega) y T hT
  have h3 := rho_isCommProd_three hσ (by omega) v₂ S₂ h₂
  exact ((h0.mul h1).mul h2).mul h3

end NikolovSegal.Quasisimple.Width.SU
