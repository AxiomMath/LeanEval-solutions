module

public import LeanEval.Ore.Lie.ReeF4.Gauss.H2DescentDefs
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Prop
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Descent
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Psi

/-!
# `ree4_h2` descent, `Y_A` moves (P7)

Table (from `ZA`): `x'2 = x7 σc + x4 c σc`, `x'5 = x4 σc`, `x'9 = x10 σc + σx4 c σc + σx7 c`, `x'6 = x6 + c x8`.
Stage 0 (`x4, x7` or `x10 ≠ 0`): one `Y_A(c)`, `c ≠ 0` (generic), exits.  Stage 2 (only `x8`): `x'6 = c x8 ≠ 0`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4 CFSG.SectionRank.LargeRee

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(descent, `Y_A` step)** stage `0` or `2`: a `Y_A(w)`-conjugate exits or has smaller stage. -/
theorem ree4_descent_stepA (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1)) {x : Fin 12 → K}
    (hx0 : x 0 = 0) (hx1 : x 1 = 0) (hx2 : x 2 = 0) (hxA : ¬ (x 3 ≠ 0 ∨ x 5 ≠ 0 ∨ x 9 ≠ 0))
    (hx : x ≠ 0) (hst : ree4Stage x ≠ 1) :
    ∃ w : K, ∃ x' : Fin 12 → K, reeF4Y hK w * ucElt hK x * (reeF4Y hK w)⁻¹ = ucElt hK x' ∧ x' 0 = 0 ∧
      (x' 1 ≠ 0 ∨ x' 2 ≠ 0 ∨ (x' 3 ≠ 0 ∨ x' 5 ≠ 0 ∨ x' 9 ≠ 0) ∨ ree4Stage x' < ree4Stage x) := by
  obtain ⟨h3, h5, h9⟩ : x 3 = 0 ∧ x 5 = 0 ∧ x 9 = 0 := by
    push Not at hxA; exact hxA
  rcases ree4_deep_classify hx0 hx1 hx2 h3 h5 h9 hx with c | ⟨⟨e4, e7, e10⟩, c⟩ | ⟨e4, e7, e10, e6, e11, e8⟩
  · obtain ⟨x', he, e0, hex⟩ := ree4_descent_stage0 hK hx0 hx1 hx2 h3 h5 h9 c
    refine ⟨1, x', he, e0, ?_⟩
    rcases hex with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exfalso; apply hst
    unfold ree4Stage
    simp [e4, e7, e10, c]
  · obtain ⟨x', he, f0, f1, f2, f3, f5, f9, f4, f7, f10, f6⟩ :=
      ree4_descent_stage2 hK hx0 hx1 hx2 h3 h5 h9 e4 e7 e10 e6 e11 e8
    refine ⟨1, x', he, f0, Or.inr (Or.inr (Or.inr ?_))⟩
    have h1 : ree4Stage x' = 1 := by
      unfold ree4Stage
      simp [f4, f7, f10, f6]
    have h2 : ree4Stage x = 2 := by
      unfold ree4Stage
      simp [e4, e7, e10, e6, e11]
    omega

end CFSG.LeanEval.Ore
