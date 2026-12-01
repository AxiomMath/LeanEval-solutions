module

public import LeanEval.Ore.Lie.ExcResidue.WeylConjTor
public import LeanEval.Ore.Lie.ExcResidue.WeylFlipOdd

/-!
# F4(3), piece (4): the inverter `ω = ṅ_w · t`, finite data

`w = w₀ w₀^J` (`J = {α1, α2, α4}`), a reduced word of length 20 in the simple reflections (0-indexed).
It swaps `α1 ↔ α2` and fixes `α4`; the signs of `nWord w` on `±α_j` agree, and a torus correction `t`
(a product of `h_{α_j}(-1)`) makes them all `+1`.  Also `ω z ω⁻¹ = z · h_{α4}(-1)`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LeanEval.Ore.ExcSmall CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- the Weyl word `w₀ w₀^J` -/
@[expose] def wF4 : List (Fin Tag.F4.rank) :=
  ([2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2] : List (Fin 4))

/-- the simple root `α_j` -/
@[expose] def sgl (j : Fin Tag.F4.rank) : Fin Tag.F4.rank → ℤ := Pi.single j 1

/-- the graph flip on `{α1, α2, α4}` -/
@[expose] def swp : Fin Tag.F4.rank → Fin Tag.F4.rank := ![1, 0, 2, 3]

/-- `h_{α_j}(-1)` as torus parameters -/
@[expose] def fF4 (j : Fin Tag.F4.rank) : Fin Tag.F4.rank → (ZMod 3)ˣ :=
  fun l => (-1 : (ZMod 3)ˣ) ^ Tag.F4.cartan j l

/-- the torus correction with exponent vector `n` -/
@[expose] def bOf (n : Fin Tag.F4.rank → Fin 2) : Fin Tag.F4.rank → (ZMod 3)ˣ :=
  fF4 0 ^ (n 0).val * fF4 1 ^ (n 1).val * fF4 2 ^ (n 2).val * fF4 3 ^ (n 3).val

theorem img_pos : ∀ j : Fin Tag.F4.rank, (j.val = 0 ∨ j.val = 1 ∨ j.val = 3) →
    wordImage Tag.F4 wF4 (sgl j) = sgl (swp j) := by decide +kernel

theorem img_neg : ∀ j : Fin Tag.F4.rank, (j.val = 0 ∨ j.val = 1 ∨ j.val = 3) →
    wordImage Tag.F4 wF4 (-(sgl j)) = -(sgl (swp j)) := by decide +kernel

theorem exists_corr : ∃ n : Fin Tag.F4.rank → Fin 2,
    (∀ j : Fin Tag.F4.rank, (j.val = 0 ∨ j.val = 1 ∨ j.val = 3) →
      (((wordSign Tag.F4 wF4 (sgl j) : ℤ) : ZMod 3) * ((rootChar (bOf n) (sgl j) : (ZMod 3)ˣ) : ZMod 3) = 1 ∧
      ((wordSign Tag.F4 wF4 (-(sgl j)) : ℤ) : ZMod 3) *
        ((rootChar (bOf n) (-(sgl j)) : (ZMod 3)ˣ) : ZMod 3) = 1)) ∧
    torAct Tag.F4 wF4 (fF4 2) = fF4 2 * fF4 3 := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.F4Three
