module

public import LeanEval.Ore.Lie.F4.GaussH2FnNat
public import LeanEval.Ore.Lie.F4.GaussH2GenE
public import CFSG.Blueprint.ChevalleyRoots
public import CFSG.Blueprint.ChevalleyInfinitesimals
public import CFSG.Blueprint.ChevalleyStrings

/-!
# H2′ char-free B2 (raising side): `gen_E_grp` (no `UnitStr`)

A matrix commuting with every divided power `En j n` (`n ≥ 1`) and killing the lowest vector is
zero.  Each non-lowest label is reached from a later one by a divided power with coefficient `1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

theorem gen_factN_E_G2 : ∀ β ∈ rootFinset Tag.G2,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.G2) ∨
    (∀ γ ∈ rootFinset Tag.G2, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E_F4 : ∀ β ∈ rootFinset Tag.F4,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.F4) ∨
    (∀ γ ∈ rootFinset Tag.F4, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E_D4 : ∀ β ∈ rootFinset Tag.D4,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.D4) ∨
    (∀ γ ∈ rootFinset Tag.D4, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E_E6 : ∀ β ∈ rootFinset Tag.E6,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.E6) ∨
    (∀ γ ∈ rootFinset Tag.E6, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E_E7 : ∀ β ∈ rootFinset Tag.E7,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.E7) ∨
    (∀ γ ∈ rootFinset Tag.E7, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E_E8 : ∀ β ∈ rootFinset Tag.E8,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset Tag.E8) ∨
    (∀ γ ∈ rootFinset Tag.E8, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_factN_E (τ : Tag) : ∀ β ∈ rootFinset τ,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β - Pi.single j 1 ∈ rootFinset τ) ∨
    (∀ γ ∈ rootFinset τ, γ ≠ β → height β < height γ) := by
  cases τ
  exacts [gen_factN_E_G2, gen_factN_E_F4, gen_factN_E_D4, gen_factN_E_E6, gen_factN_E_E7,
    gen_factN_E_E8]

end CFSG.LeanEval.Ore.Chev
