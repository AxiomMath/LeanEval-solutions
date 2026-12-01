module

public import LeanEval.Ore.Sporadic.Co1.Class
import CFSG.Certificates.Kernel.Common.Harness

/-!
# Flat words in the two seed generators

`Ex.flat` expands an expression to a word over `0 = a`, `1 = b` (no inverse letters, since
`a² = 1` and `b⁻¹ = b²`); `Ex.elt` equals the product of the word.
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.Co1S

open CFSG.Sporadic.Co1Schreier CFSG.KC.Co1B CFSG.KC.Co1F2

theorem pb_sq : mulWK PB PB = PBi :=
  Nat.eq_of_beq_eq_true (by quickRfl)

theorem lelt_zero : lelt 0 = A₁ := by unfold lelt; simp

theorem lelt_one' : lelt 1 = A₁⁻¹ := by unfold lelt; simp

theorem lelt_two : lelt 2 = A₂ := by unfold lelt; simp

theorem lelt_ge (c : Nat) (h : 3 ≤ c) : lelt c = A₂⁻¹ := by
  unfold lelt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lelt_one : lelt 1 = lelt 0 := by
  have h1 := lp_rep 1
  have h0 := lp_rep 0
  have e : lp 1 = lp 0 := by simp [lp]
  rw [e] at h1
  exact h1.eq h0

theorem lelt_three : lelt 3 = lelt 2 * lelt 2 := by
  have h1 := lp_rep 3
  have h2 := mrep_mulWK (lp_rep 2) (lp_rep 2)
  have e3 : lp 3 = PBi := by simp [lp]
  have e2 : lp 2 = PB := by simp [lp]
  rw [e3] at h1
  rw [e2, pb_sq] at h2
  exact h1.eq h2

/-- Letter `0 = a`, `1 = b`. -/
@[expose] noncomputable def gen (c : Nat) : GL24 := if c = 0 then lelt 0 else lelt 2

/-- Product of a word. -/
@[expose] noncomputable def wordElt (l : List Nat) : GL24 := (l.map gen).prod

theorem wordElt_append (l m : List Nat) : wordElt (l ++ m) = wordElt l * wordElt m := by
  simp [wordElt]

theorem wordElt_flatten (L : List (List Nat)) : wordElt L.flatten = (L.map wordElt).prod := by
  induction L with
  | nil => simp [wordElt]
  | cons l L ih => simp [wordElt_append, ih]

theorem wordElt_replicate (l : List Nat) (k : Nat) :
    wordElt (List.replicate k l).flatten = wordElt l ^ k := by
  rw [wordElt_flatten]
  simp

namespace Ex

/-- Flat word of an expression (letters `0 = a`, `1 = b`). -/
@[expose] def flat : Ex → List Nat
  | w l => l.flatMap fun c => if c = 0 ∨ c = 1 then [0] else if c = 2 then [1] else [1, 1]
  | mul a b => a.flat ++ b.flat
  | pow a k => (List.replicate k a.flat).flatten

theorem foldl_prod (l : List Nat) (x : GL24) :
    l.foldl (fun x c => x * lelt c) x = x * (l.map lelt).prod := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih => simp [ih, mul_assoc]

theorem elt_eq_wordElt (e : Ex) : e.elt = wordElt e.flat := by
  induction e with
  | w l =>
    unfold elt flat
    rw [foldl_prod, one_mul]
    induction l with
    | nil => simp [wordElt]
    | cons c l ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, wordElt_append, ← ih]
      congr 1
      by_cases h0 : c = 0 ∨ c = 1
      · rcases h0 with rfl | rfl
        · simp [wordElt, gen, lelt_zero]
        · simp [wordElt, gen, lelt_one, lelt_zero]
      · by_cases h2 : c = 2
        · subst h2; simp [wordElt, gen, lelt_two, lelt_zero]
        · have h3 : lelt c = lelt 3 := by
            rw [lelt_ge c (by omega), lelt_ge 3 (by omega)]
          rw [h3, lelt_three]
          have hc : ¬ c = 0 := fun h => h0 (Or.inl h)
          have hc1 : ¬ c = 1 := fun h => h0 (Or.inr h)
          simp [h0, h2, hc, hc1, wordElt, gen, lelt_two, lelt_zero]
  | mul a b iha ihb => simp [elt, flat, wordElt_append, iha, ihb]
  | pow a k iha => simp [elt, flat, wordElt_replicate, iha]

end Ex

end CFSG.LeanEval.Ore.Co1S
