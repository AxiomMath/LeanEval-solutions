module

public import LeanEval.Ore.Lie.POmegaPlus.Normalizes
public import LeanEval.Ore.Lie.POmegaPlus.Triangular
public import LeanEval.Ore.Lie.POmegaPlus.Regular

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- **Piece 1 (regular torus).** For `|K| ≥ 2n+1` there is `h = diag(t₁..tₙ,tₙ⁻¹..t₁⁻¹) ∈ Ω`
with all `tᵢ^{±1}` and all `tᵢ tⱼ^{±1}` (`i≠j`) distinct from `1`, such that every element of `U`
(resp. `V`) has the form `x⁻¹ h x h⁻¹` (resp. `h y h⁻¹ y⁻¹`) with `x, y ∈ Ω`.
(Proof idea: `u ↦ u⁻¹ (h u h⁻¹)` is injective on the finite group `U`, via `h` fixed-point-free;
note `U` is a group: upper unitriangular elements of `Ω`.  Cf. `mem_commutatorSet_of_fixedPointFree`.) -/
theorem omegaPlus_regular (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) :
    ∃ h : GL (Fin n ⊕ Fin n) K, h ∈ StatedOmega (StatedQuadPlus n K) ∧
      (∀ u ∈ uSet n K, ∃ x ∈ StatedOmega (StatedQuadPlus n K), u = x⁻¹ * h * x * h⁻¹) ∧
      (∀ v ∈ vSet n K, ∃ y ∈ StatedOmega (StatedQuadPlus n K), v = h * y * h⁻¹ * y⁻¹) :=
  exists_regular_torus_omega hn hq

end CFSG.LeanEval.Ore
