module

public import LeanEval.Ore.Lie.GLNielsen.SchurStep
public import LeanEval.Ore.Lie.GLNielsen.CommonCompl
public import LeanEval.Ore.Lie.GLNielsen.NormalFormAux1
public import LeanEval.Ore.Lie.GLNielsen.NormalFormAux2
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# N3 (part 2): the normal form `NF0` from an anti-invariant 2-space
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `M` invertible and `v, w, Mv, Mw` independent there is a basis `(a | l | g)` of `K^ι`
(columns of `Bs`, `a = M⁻¹ g`, `g = (v, w)`) in which `M` has the shape `NF0` with `C'` invertible.
Proof (see tasks notes): `T = ⟨v,w⟩`, `U₁ = M T`, `U₂ = M⁻¹ T`, `T ∩ U_i = 0`.  `exists_extend_avoiding`
gives `H ≥ T` with `H ∩ U₁ = H ∩ U₂ = 0`, `finrank H + 2 = n`.  `L = H ∩ M⁻¹ H` (finrank `n - 4`, since
`U₂ ⊕ H = K^n` and `U₂ ≤ M⁻¹ H`), `L ∩ T = 0` (`x ∈ T`, `M x ∈ H`, `M x ∈ U₁` ⇒ `M x = 0`),
`H = L ⊕ T`, and `a | l | g` is a basis because `span(l ∪ g) ≤ H` and `U₂ ∩ H = 0`.
Shape: `M a_j = g_j`; `M l_k ∈ H = span(l ∪ g)` (no `a`-component); the `a`-components of `M g_j` form `C'`,
injective because `M g_j`-combinations in `H` lie in `U₁ ∩ H = 0`. -/
theorem exists_normal_form {M : Matrix ι ι K} (hM : IsUnit M.det) {v w : ι → K}
    (hli : LinearIndependent K ![v, w, M *ᵥ v, M *ᵥ w]) :
    ∃ (m : ℕ) (_ : m + 4 = Fintype.card ι)
      (Bs : Matrix ι (Fin 2 ⊕ (Fin m ⊕ Fin 2)) K) (Bi : Matrix (Fin 2 ⊕ (Fin m ⊕ Fin 2)) ι K)
      (C' : Matrix (Fin 2) (Fin 2) K) (Bm : Matrix (Fin m) (Fin m) K) (Dm : Matrix (Fin m) (Fin 2) K)
      (Xm : Matrix (Fin 2) (Fin m) K) (Ym : Matrix (Fin 2) (Fin 2) K),
      Bi * Bs = 1 ∧ Bs * Bi = 1 ∧ IsUnit C'.det ∧ M * Bs = Bs * NF0 C' Bm Dm Xm Ym := by
  obtain ⟨m, hm, l, hind, hdis, hMl⟩ := exists_basis_data hM hli
  obtain ⟨Bs, Bi, C', Bm, Dm, Xm, Ym, h⟩ := normal_form_of_data hM hm l hind hdis hMl
  exact ⟨m, hm, Bs, Bi, C', Bm, Dm, Xm, Ym, h⟩

end CFSG.LeanEval.Ore.GLNielsen
