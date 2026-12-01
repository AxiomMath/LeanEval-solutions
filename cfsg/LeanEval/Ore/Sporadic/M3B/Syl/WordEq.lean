module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0Base
public import LeanEval.Ore.Sporadic.M3B.OrderA.Words
public import LeanEval.Ore.Sporadic.M3B.OrderA.Sweep

/-!
# M-3B P9 (Sylow data): kernel-checked identities between words in `gen1, gen2, gen3`

A word is a list of codes `2*i + e` (`e = 1` for the inverse of `gen_{i+1}`); `g0 0 = gen1`, etc.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

theorem evalW_append (g : ℕ → GL (Fin 12) (ZMod 3)) (w1 w2 : List ℕ) :
    evalW g (w1 ++ w2) = evalW g w1 * evalW g w2 := by
  induction w1 with
  | nil => simp [evalW_nil]
  | cons c w ih => rw [List.cons_append, evalW_cons, evalW_cons, ih, mul_assoc]

/-- packed equality of two words -/
@[expose] def wordEq (w1 w2 : List ℕ) : Bool :=
  w1.all (fun c => decide (c / 2 < 3)) && w2.all (fun c => decide (c / 2 < 3)) &&
    ((pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w1).1 == (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w2).1)

theorem pk_word (w : List ℕ) (h : ∀ c ∈ w, c / 2 < 3) :
    (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w).1 =
      cM 128 ((evalW g0 w : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) :=
  by
  have := pk_spec (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) g0 3 letM0 invM0
    hlet0 hinv0 w h
  rw [this]

theorem wordEq_spec (w1 w2 : List ℕ) (h : wordEq w1 w2 = true) : evalW g0 w1 = evalW g0 w2 := by
  unfold wordEq at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : ∀ c ∈ w1, c / 2 < 3 := fun c hc => by
    have := List.all_eq_true.1 h1 c hc
    exact of_decide_eq_true this
  have h2' : ∀ c ∈ w2, c / 2 < 3 := fun c hc => by
    have := List.all_eq_true.1 h2 c hc
    exact of_decide_eq_true this
  have e1 := pk_word w1 h1'
  have e2 := pk_word w2 h2'
  have h4 := eq_of_beq h3
  rw [e1, e2] at h4
  exact Units.ext (cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) h4)

theorem wordNe_spec (w1 w2 : List ℕ) (h1 : ∀ c ∈ w1, c / 2 < 3) (h2 : ∀ c ∈ w2, c / 2 < 3)
    (h : ((pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w1).1 == (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w2).1) = false) :
    evalW g0 w1 ≠ evalW g0 w2 := by
  intro e
  rw [pk_word w1 h1, pk_word w2 h2, e] at h
  simp at h

end CFSG.LeanEval.Ore.M3B
