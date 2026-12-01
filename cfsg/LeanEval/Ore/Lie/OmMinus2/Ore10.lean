module

public import LeanEval.Ore.Lie.OmMinus2.Final
public import LeanEval.Ore.Lie.OmMinus2.InstO10

/-!
# Ore for `PΩ⁻₁₀(2)`, i.e. `StatedQuadMinus 5` over a field with two elements
-/

public section

namespace CFSG.LeanEval.Ore.OmM2

open CFSG.Open

/-- Every element of `StatedProj (StatedOmega (StatedQuadMinus 5 K b c))` is a commutator when
`|K| = 2` (so `b = c = 1`): `PΩ⁻₁₀(2) = Ω⁻₁₀(2)`, via a CertKitOm class-partition certificate. -/
theorem ore_POmegaMinus_two_five (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    commutatorSet (StatedProj (StatedOmega (StatedQuadMinus 5 K b c))) = Set.univ :=
  ore_statedProj_of_orth 4 InstO10.ore_Omega K hK b c hbc

/-- Elementwise form for `CommModScalar 4 K b c` (take `z = 1`). -/
theorem exists_comm_two_four (K : Type) [Field K] [Finite K] (hK : Nat.card K = 2) (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (g : GL (Idx 4) K)
    (hg : g ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore 4 K b c)) :
    ∃ x ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore 4 K b c),
      ∃ y ∈ StatedOmega (CFSG.MatrixModel.minusQuadCore 4 K b c), x * y * x⁻¹ * y⁻¹ = g :=
  exists_comm_of_orth 4 InstO10.ore_Omega K hK b c hbc g hg

end CFSG.LeanEval.Ore.OmM2
