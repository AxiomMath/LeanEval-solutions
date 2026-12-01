module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.JLine

set_option maxSynthPendingDepth 3

/-!
# Bounding the contribution of `j = 0, 1728` to an `ellSum`
-/

@[expose] public section

namespace RamanujanPetersson

/-- In characteristic `≠ 2, 3`, a bounded function summed over the elliptic curves with
`c₄ = 0` or `c₆ = 0` contributes at most `2 q⁴ B`. -/
theorem abs_ellSum_c4_c6_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (g : WeierstrassCurve F → ℤ) (B : ℤ)
    (hB : ∀ W, |g W| ≤ B) :
    |ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then g W else 0)| ≤
      2 * (Fintype.card F : ℤ) ^ 4 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, 0, 0, 0, 0⟩)
  have hcard := card_j_eq_zero_or_1728_le h2 h3
  have hcard' : (ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℤ) else 0)) ≤
      2 * (Fintype.card F : ℤ) ^ 4 := by
    have : ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℤ) else 0) =
        ((ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℕ) else 0) : ℕ) : ℤ) := by
      unfold ellSum; push_cast; simp only [apply_ite Nat.cast]
    rw [this]; exact_mod_cast hcard
  calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin 5 → F => (weierstrassOfCoeffs a).Δ ≠ 0),
        |if (weierstrassOfCoeffs a).c₄ = 0 ∨ (weierstrassOfCoeffs a).c₆ = 0 then
          g (weierstrassOfCoeffs a) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin 5 → F => (weierstrassOfCoeffs a).Δ ≠ 0),
        B * (if (weierstrassOfCoeffs a).c₄ = 0 ∨ (weierstrassOfCoeffs a).c₆ = 0 then (1 : ℤ)
          else 0) := by
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs
        · simpa using hB _
        · simpa using hB0
    _ = B * ellSum F (fun W => if W.c₄ = 0 ∨ W.c₆ = 0 then (1 : ℤ) else 0) := by
        rw [← Finset.mul_sum]; rfl
    _ ≤ B * (2 * (Fintype.card F : ℤ) ^ 4) := mul_le_mul_of_nonneg_left hcard' hB0
    _ = _ := by ring

end RamanujanPetersson
