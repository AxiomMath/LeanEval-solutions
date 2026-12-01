module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSp.Borel
public import LeanEval.Ore.Lie.PSp.Gauss.LU

/-!
# Ore for `PSp`: Gauss step (Ellers–Gordeev), Borel version

Every element of `Sp_{2n}(K)` is conjugate, up to a scalar `ε = ±1`, to an element of `U · V`, with
`U = BorelU`, `V = BorelV` the upper / lower unitriangular subgroups in the symplectic basis
`e₁,…,eₙ,fₙ,…,f₁` (see `Borel.lean`).
(The previous Siegel-parabolic version with abelian radicals is false: `diag(1,-1,1,-1)`.)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

/-- Gauss step: every `g ≠ -1` is `Sp`-conjugate to `u⁻ u` (`BorelV · BorelU`). -/
theorem sp_gauss (n : ℕ) (K : Type) [Field K] [Finite K] (g : StatedSp n K)
    (hg : (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) ≠ -1) :
    ∃ (k x z : StatedSp n K), x ∈ BorelV n K ∧ z ∈ BorelU n K ∧ k * g * k⁻¹ = x * z := by
  obtain ⟨k, L, U, hk, hL, hU, hLo, hUp, e⟩ :=
    PSpGauss.gauss_matrix (((g : StatedSp n K) : GL (Fin n ⊕ Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (isSp_of_mem g) hg
  refine ⟨(spGL k hk)⁻¹, spGL L hL, spGL U hU, hLo, hUp, ?_⟩
  rw [inv_inv, spGL_mul, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Subtype.ext; apply Units.ext
  exact e

end CFSG.LeanEval.Ore
