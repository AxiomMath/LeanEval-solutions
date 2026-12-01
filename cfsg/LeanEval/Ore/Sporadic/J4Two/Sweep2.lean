module

public import LeanEval.Ore.Sporadic.J4Two.Sweep

/-!
# J4-2: the class sweep in `J`

For words `a b` in the letters of `Hj`: if `f a b` (the linear map of `sweep_comm`, built from `foldr act`)
is onto `[0, 2048)`, then `η_t * ⁅a, b⁆ ∈ commutatorSet J` for every `t < 2048`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.LeanEval.Ore.J4Loc

attribute [local instance] commutatorElement

/-- the sweep map `f a b (c1, c2)` -/
@[expose] def fmap (a b : List ℤ) (c1 c2 : ℕ) : ℕ :=
  (a.foldr act c1) ^^^ ((a ++ b).foldr act c2) ^^^ ((a ++ b).foldr act c1) ^^^
    ((a ++ b ++ invWord a).foldr act c2)

theorem wordProd_append (a b : List ℤ) : wordProd xJ (a ++ b) = wordProd xJ a * wordProd xJ b := by
  simp [wordProd_xJ]

theorem XJ_neg {ℓ : ℤ} (hℓ : ℓ ∈ letters) : XJ (-ℓ) = (XJ ℓ)⁻¹ := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [XJ_neg_one, XJ_one]
  · rw [XJ_neg_two, XJ_two]
  · rw [XJ_neg_three, XJ_three]
  · rw [neg_neg, XJ_neg_one, inv_inv, XJ_one]
  · rw [neg_neg, XJ_neg_two, inv_inv, XJ_two]
  · rw [neg_neg, XJ_neg_three, inv_inv, XJ_three]

theorem neg_mem_letters {ℓ : ℤ} (hℓ : ℓ ∈ letters) : -ℓ ∈ letters := by
  simp only [letters, List.mem_cons, List.not_mem_nil, or_false] at hℓ ⊢
  omega

theorem wordProd_invWord {w : List ℤ} (hw : ∀ ℓ ∈ w, ℓ ∈ letters) :
    wordProd xJ (invWord w) = (wordProd xJ w)⁻¹ := by
  induction w with
  | nil => simp [invWord, wordProd_xJ]
  | cons ℓ w ih =>
    have hℓ := hw ℓ (List.mem_cons_self ..)
    have hw' : ∀ ℓ' ∈ w, ℓ' ∈ letters := fun ℓ' h => hw ℓ' (List.mem_cons_of_mem _ h)
    have e : invWord (ℓ :: w) = invWord w ++ [-ℓ] := by
      simp [invWord, List.reverse_cons]
    rw [e, wordProd_append, ih hw']
    simp [wordProd_xJ, XJ_neg hℓ, mul_inv_rev]

theorem invWord_letters {w : List ℤ} (hw : ∀ ℓ ∈ w, ℓ ∈ letters) : ∀ ℓ ∈ invWord w, ℓ ∈ letters := by
  intro ℓ h
  simp only [invWord, List.mem_map, List.mem_reverse] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact neg_mem_letters (hw x hx)

set_option maxRecDepth 100000 in
theorem class_sweep (a b : List ℤ) (ha : ∀ ℓ ∈ a, ℓ ∈ letters) (hb : ∀ ℓ ∈ b, ℓ ∈ letters)
    (hsol : ∀ t < 2048, ∃ c1 c2, fmap a b c1 c2 = t) :
    ∀ t < 2048, eta uJ 11 t * ⁅wordProd xJ a, wordProd xJ b⁆ ∈ commutatorSet J := by
  have hM := j4Facts.mat
  have hab : ∀ ℓ ∈ a ++ b, ℓ ∈ letters := by
    intro ℓ h; rcases List.mem_append.1 h with h | h
    · exact ha ℓ h
    · exact hb ℓ h
  have habA : ∀ ℓ ∈ a ++ b ++ invWord a, ℓ ∈ letters := by
    intro ℓ h; rcases List.mem_append.1 h with h | h
    · exact hab ℓ h
    · exact invWord_letters ha ℓ h
  intro t ht
  obtain ⟨c1, c2, hc⟩ := hsol t ht
  have h := sweep_comm (eta uJ 11) (eta_zero uJ 11)
    (fun c d => (eta_xor (elem_uJ hM) (m := 11) le_rfl c d).symm) (wordProd xJ a) (wordProd xJ b)
    (a.foldr act) ((a ++ b).foldr act) ((a ++ b ++ invWord a).foldr act)
    (fun c => wordElt_conj hM a ha c)
    (fun c => by rw [← wordProd_append]; exact wordElt_conj hM (a ++ b) hab c)
    (fun c => by
      rw [show wordProd xJ a * wordProd xJ b * (wordProd xJ a)⁻¹ = wordProd xJ (a ++ b ++ invWord a) by
        rw [wordProd_append, wordProd_append, wordProd_invWord ha]]
      exact wordElt_conj hM _ habA c) c1 c2
  refine ⟨wordProd xJ a * eta uJ 11 c1, wordProd xJ b * eta uJ 11 c2, ?_⟩
  rw [h]
  have : (a.foldr act c1 ^^^ (a ++ b).foldr act c2 ^^^ (a ++ b).foldr act c1 ^^^
      (a ++ b ++ invWord a).foldr act c2) = t := hc
  rw [this, commutatorElement_def]

end CFSG.LeanEval.Ore.J4Two
