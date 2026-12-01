module

public import CFSG.Blueprint.ChevalleyRoots

/-!
# H2′ char-free B2: root-lattice facts for `gen_F_grp`

Like `gen_fact_F`, but the lowering step is from a root `β` with `β ≠ ±α_j`, `β + α_j` a root.
-/

public section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem gen_factN_F_G2 : ∀ β ∈ rootFinset Tag.G2,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.G2) ∨
    (∀ γ ∈ rootFinset Tag.G2, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F_F4 : ∀ β ∈ rootFinset Tag.F4,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.F4) ∨
    (∀ γ ∈ rootFinset Tag.F4, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F_D4 : ∀ β ∈ rootFinset Tag.D4,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.D4) ∨
    (∀ γ ∈ rootFinset Tag.D4, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F_E6 : ∀ β ∈ rootFinset Tag.E6,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.E6) ∨
    (∀ γ ∈ rootFinset Tag.E6, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F_E7 : ∀ β ∈ rootFinset Tag.E7,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.E7) ∨
    (∀ γ ∈ rootFinset Tag.E7, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F_E8 : ∀ β ∈ rootFinset Tag.E8,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset Tag.E8) ∨
    (∀ γ ∈ rootFinset Tag.E8, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_factN_F (τ : Tag) : ∀ β ∈ rootFinset τ,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β ≠ Pi.single j 1 ∧ β ≠ -Pi.single j 1 ∧ β + Pi.single j 1 ∈ rootFinset τ) ∨
    (∀ γ ∈ rootFinset τ, γ ≠ β → height γ < height β) := by
  cases τ
  exacts [gen_factN_F_G2, gen_factN_F_F4, gen_factN_F_D4, gen_factN_F_E6, gen_factN_F_E7, gen_factN_F_E8]

end CFSG.LeanEval.Ore.Chev
