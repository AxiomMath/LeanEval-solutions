module

public import CFSG.Blueprint.ChevalleyRoots

/-!
# H2′ W2: per-tag root-lattice facts for the generation lemmas

Every root is `-α_i`, or can be reached by a lowering from a root of larger height, or is the
unique root of maximal height (and the mirror statements for raising).
-/

public section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem gen_fact_F_G2 : ∀ β ∈ rootFinset Tag.G2,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.G2 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.G2, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_G2 : ∀ β ∈ rootFinset Tag.G2,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.G2 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.G2, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F_F4 : ∀ β ∈ rootFinset Tag.F4,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.F4 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.F4, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_F4 : ∀ β ∈ rootFinset Tag.F4,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.F4 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.F4, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F_D4 : ∀ β ∈ rootFinset Tag.D4,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.D4 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.D4, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_D4 : ∀ β ∈ rootFinset Tag.D4,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.D4 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.D4, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F_E6 : ∀ β ∈ rootFinset Tag.E6,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.E6 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E6, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_E6 : ∀ β ∈ rootFinset Tag.E6,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.E6 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E6, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F_E7 : ∀ β ∈ rootFinset Tag.E7,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.E7 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E7, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_E7 : ∀ β ∈ rootFinset Tag.E7,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.E7 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E7, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F_E8 : ∀ β ∈ rootFinset Tag.E8,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset Tag.E8 ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E8, γ ≠ β → height γ < height β) := by decide +kernel

theorem gen_fact_E_E8 : ∀ β ∈ rootFinset Tag.E8,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset Tag.E8 ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset Tag.E8, γ ≠ β → height β < height γ) := by decide +kernel

theorem gen_fact_F (τ : Tag) : ∀ β ∈ rootFinset τ,
    (∃ i, β = -Pi.single i 1) ∨
    (∃ j, β + Pi.single j 1 ∈ rootFinset τ ∧ β + Pi.single j 1 ≠ -Pi.single j 1) ∨
    (∀ γ ∈ rootFinset τ, γ ≠ β → height γ < height β) := by
  cases τ
  exacts [gen_fact_F_G2, gen_fact_F_F4, gen_fact_F_D4, gen_fact_F_E6, gen_fact_F_E7, gen_fact_F_E8]

theorem gen_fact_E (τ : Tag) : ∀ β ∈ rootFinset τ,
    (∃ i, β = Pi.single i 1) ∨
    (∃ j, β - Pi.single j 1 ∈ rootFinset τ ∧ β - Pi.single j 1 ≠ Pi.single j 1) ∨
    (∀ γ ∈ rootFinset τ, γ ≠ β → height β < height γ) := by
  cases τ
  exacts [gen_fact_E_G2, gen_fact_E_F4, gen_fact_E_D4, gen_fact_E_E6, gen_fact_E_E7, gen_fact_E_E8]

end CFSG.LeanEval.Ore.Chev
