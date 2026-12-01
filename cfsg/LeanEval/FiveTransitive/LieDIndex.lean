module

public import CFSG.Open.StatedDefs
public import LeanEval.FiveTransitive.LieDPlus
public import LeanEval.FiveTransitive.LieDMinus
public import LeanEval.FiveTransitive.LieDXPlusMain
public import LeanEval.FiveTransitive.LieDXMinusMain

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Open

/-- **OPEN (`p = 2`).** Every proper subgroup of `PΩ^±(2r, Q)`, `Q = 2^f`, `r ≥ 4`, has index at least
`(Q+1)·Q^(2r-4)`.  (ft-w-psr proves the stronger `2 Q^(2r-3)` in `LieDX*.lean`; the char-2
Heisenberg datum needs the quadratic-form parametrisation, `V2` here uses `2⁻¹`.) -/
theorem index_ge_pOmega_even {G : Type} [Group G] [Finite G] {t : StatedLieTag}
    (ht : t = .POmegaPlus ∨ t = .POmegaMinus) {r p f : ℕ} (hp2 : p = 2)
    (hG : StatedClassicalModel G t r p f) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f + 1) * (p ^ f) ^ (2 * r - 4) ≤ H.index := by
  subst hp2
  have hr : 4 ≤ r := by rcases ht with rfl | rfl <;> exact hG.1.2.2
  have hb : 2 * (2 ^ f) ^ (2 * r - 3) ≤ H.index := by
    rcases ht with rfl | rfl
    · exact DX.index_ge_pOmegaPlus_even hG H hH
    · exact DX.index_ge_pOmegaMinus_even hG H hH
  have he : 2 * r - 3 = (2 * r - 4) + 1 := by omega
  rw [he, pow_succ] at hb
  have hQ : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  calc (2 ^ f + 1) * (2 ^ f) ^ (2 * r - 4) ≤ (2 * 2 ^ f) * (2 ^ f) ^ (2 * r - 4) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 * ((2 ^ f) ^ (2 * r - 4) * 2 ^ f) := by ring
    _ ≤ H.index := hb

/-- **(b) Minimal index.** Every proper subgroup of `PΩ^±(2r, Q)`, `Q = p^f`, `r ≥ 4`, has index at
least `(Q+1)·Q^(2r-4)` (the true minimal index is the number of singular points
`(Q^r ∓ 1)(Q^(r-1) ± 1)/(Q-1)`).  `p` odd: proved by the Heisenberg orbit bound
(`index_pOmegaPlus_odd`, `index_pOmegaMinus_odd`); `p = 2`: `index_ge_pOmega_even` (open). -/
theorem index_ge_pOmega {G : Type} [Group G] [Finite G] {t : StatedLieTag}
    (ht : t = .POmegaPlus ∨ t = .POmegaMinus) {r p f : ℕ}
    (hG : StatedClassicalModel G t r p f) (H : Subgroup G) (hH : H ≠ ⊤) :
    (p ^ f + 1) * (p ^ f) ^ (2 * r - 4) ≤ H.index := by
  by_cases hp2 : p = 2
  · exact index_ge_pOmega_even ht hp2 hG H hH
  · have hr : 4 ≤ r := by rcases ht with rfl | rfl <;> exact hG.1.2.2
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
    have e : 2 * (m + 4) - 4 = 2 * m + 4 := by omega
    rw [e]
    rcases ht with rfl | rfl
    · exact index_pOmegaPlus_odd hG hp2 H hH
    · exact index_pOmegaMinus_odd hG hp2 H hH

end CFSG.Applications.LeanEval.FiveTransitive
