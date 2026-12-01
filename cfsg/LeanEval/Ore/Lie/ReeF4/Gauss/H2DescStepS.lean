module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescentDefs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop
public import LeanEval.Ore.Lie.ReeF4.Gauss.SzCoord
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Descent
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Psi

/-!
# `ree4_h2` descent, `Y_S` move (P7)

Table (from `ZS`, coords `{4,6,7,8,10,11}`): `x'10 = x10 + x6 v + x11 σt`, `x'11 = x11 + x6 t`, ...
Stage 1 (`x4 = x7 = x10 = 0`, `x6` or `x11 ≠ 0`): some `Y_S` element makes `x'10 ≠ 0`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(descent, `Y_S` step)** stage `1`: a `Y_S`-conjugate has `x'10 ≠ 0`. -/
theorem ree4_descent_stepS (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {x : Fin 12 → K}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hxA : ¬ (x 3 ≠ 0 ∨ x 5 ≠ 0 ∨ x 9 ≠ 0))
    (hst : ree4Stage x = 1) :
    ∃ y ∈ reeYS m K, ∃ x' : Fin 12 → K, y * ucElt hK x * y⁻¹ = ucElt hK x' ∧ x' 0 = 0 ∧ x' 10 ≠ 0 := by
  obtain ⟨h3, h5, h9⟩ : x 3 = 0 ∧ x 5 = 0 ∧ x 9 = 0 := by
    push Not at hxA; exact hxA
  have hs : x 4 = 0 ∧ x 7 = 0 ∧ x 10 = 0 ∧ (x 6 ≠ 0 ∨ x 11 ≠ 0) := by
    unfold ree4Stage at hst
    by_cases a : x 4 ≠ 0 ∨ x 7 ≠ 0 ∨ x 10 ≠ 0
    · simp [a] at hst
    · by_cases b : x 6 ≠ 0 ∨ x 11 ≠ 0
      · push Not at a
        exact ⟨a.1, a.2.1, a.2.2, b⟩
      · simp [a, b] at hst
  obtain ⟨t, v, x', he, f0, -, -, -, -, -, f10⟩ :=
    ree4_descent_stage1 hK hx0 hx1 hx2 h3 h5 h9 hs.2.2.1 hs.2.2.2
  refine ⟨_, Subgroup.mem_map.2 ⟨reeXS hK t v, (mem_blockX_one_iff_coord hK _).2 ⟨t, v, rfl⟩, rfl⟩,
    x', he, f0, f10⟩

end CFSG.LeanEval.Ore
