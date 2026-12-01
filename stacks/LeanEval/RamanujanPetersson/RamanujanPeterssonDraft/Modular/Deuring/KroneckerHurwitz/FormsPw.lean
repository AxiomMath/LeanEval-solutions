module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.KroneckerHurwitz.Weights

set_option maxSynthPendingDepth 3

/-!
# Kronecker–Hurwitz: comparing `hurwitzWeight` with the half-weights
-/

@[expose] public section

namespace RamanujanPetersson.KH

theorem pw_weight {a b c : ℤ} (h : IsReducedForm a b c) (hb : 0 ≤ b) :
    hurwitzWeight a b c + (if 0 < b ∧ b < a ∧ a < c then 1 else 0) = 2 * wt b a c := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : b ≤ a := (abs_le.1 h2).2
  have h6 : (|b| = a ∨ a = c) → 0 ≤ b := h4
  unfold hurwitzWeight wt
  rcases lt_trichotomy b 0 with e1 | e1 | e1 <;> rcases lt_trichotomy b a with e2 | e2 | e2 <;>
  rcases lt_trichotomy a c with e3 | e3 | e3 <;>
  first | omega | (simp (disch := omega) [if_pos, if_neg]; try norm_num)

end RamanujanPetersson.KH
