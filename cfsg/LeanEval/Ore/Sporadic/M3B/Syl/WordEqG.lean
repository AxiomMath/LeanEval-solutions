module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Words
public import LeanEval.Ore.Sporadic.M3B.OrderA.Sweep

/-!
# M-3B P9 (Sylow data): kernel-checked identities between words in arbitrary packed letters
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

/-- packed equality of two words over `m` letters with packed matrices `letM`, inverses `invM` -/
@[expose] def wordEqG (letM invM : List ℕ) (m : ℕ) (w1 w2 : List ℕ) : Bool :=
  w1.all (fun c => decide (c / 2 < m)) && w2.all (fun c => decide (c / 2 < m)) &&
    ((pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM invM w1).1 ==
      (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM invM w2).1)

theorem pk_wordG (g : ℕ → GL (Fin 12) (ZMod 3)) (m : ℕ) (letM invM : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 = cM 128 ((g l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    (hinv : ∀ l < m, invM.getD l 0 = cM 128 (((g l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    (w : List ℕ) (h : ∀ c ∈ w, c / 2 < m) :
    (pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM invM w).1 =
      cM 128 ((evalW g w : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  have := pk_spec (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) g m letM invM
    hlet hinv w h
  rw [this]

theorem wordEqG_spec (g : ℕ → GL (Fin 12) (ZMod 3)) (m : ℕ) (letM invM : List ℕ)
    (hlet : ∀ l < m, letM.getD l 0 = cM 128 ((g l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    (hinv : ∀ l < m, invM.getD l 0 = cM 128 (((g l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)))
    (w1 w2 : List ℕ) (h : wordEqG letM invM m w1 w2 = true) : evalW g w1 = evalW g w2 := by
  unfold wordEqG at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h1' : ∀ c ∈ w1, c / 2 < m := fun c hc => of_decide_eq_true (List.all_eq_true.1 h1 c hc)
  have h2' : ∀ c ∈ w2, c / 2 < m := fun c hc => of_decide_eq_true (List.all_eq_true.1 h2 c hc)
  have e1 := pk_wordG g m letM invM hlet hinv w1 h1'
  have e2 := pk_wordG g m letM invM hlet hinv w2 h2'
  have h4 := eq_of_beq h3
  rw [e1, e2] at h4
  exact Units.ext (cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) h4)

end CFSG.LeanEval.Ore.M3B
