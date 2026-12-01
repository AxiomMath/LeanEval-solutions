module

public import LeanEval.FiveTransitive.PattonV
public import LeanEval.FiveTransitive.PattonRTR
public import LeanEval.FiveTransitive.PattonRTV
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

/-- **Node P-RT (R).** Every determinant-one linear automorphism of `Vz` is induced by conjugation by an
element of `SL(r+2,F)` (an element fixing the vector `e₀`). -/
theorem exists_conj_eq (ℓ : Vz r F ≃ₗ[F] Vz r F) (hℓ : LinearEquiv.det ℓ = 1) :
    ∃ g : SL r F, ∀ φ : Vz r F, g * tau φ * g⁻¹ = tau (ℓ φ) := by
  exact exists_conj_eq_aux ℓ hℓ

/-- **Node P-RT (case `V ≤ H^g`).** If some conjugate of `H` contains all of `V`, and `H ≠ ⊤`, then
`H` has index at least `(q^d - 1)/(q - 1)` (it stabilises a proper nonzero subspace configuration). -/
theorem index_ge_of_V_le (hr : 1 ≤ r) (H : Subgroup (SL r F)) (hH : H ≠ ⊤) (g : SL r F)
    (hg : ∀ φ : Vz r F, g⁻¹ * tau φ * g ∈ H) :
    Fintype.card F ^ (r + 2) - 1 ≤ H.index * (Fintype.card F - 1) := by
  exact index_ge_of_V_le_aux hr H hH g hg

end CFSG.Applications.LeanEval.FiveTransitive.Patton
