module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.FormUniq

set_option maxSynthPendingDepth 3

/-!
# Stabilisers of reduced forms
-/

@[expose] public section

namespace RamanujanPetersson

open Finset

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Explicit elements of `SL₂(ℤ)`. -/
def slOfEntries (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

def eP : SL2Z := slOfEntries 1 0 0 1 (by norm_num)
def eN : SL2Z := slOfEntries (-1) 0 0 (-1) (by norm_num)
def eS : SL2Z := slOfEntries 0 (-1) 1 0 (by norm_num)
def eS' : SL2Z := slOfEntries 0 1 (-1) 0 (by norm_num)
def g1 : SL2Z := slOfEntries 0 (-1) 1 1 (by norm_num)
def g2 : SL2Z := slOfEntries (-1) (-1) 1 0 (by norm_num)
def g3 : SL2Z := slOfEntries 0 1 (-1) (-1) (by norm_num)
def g4 : SL2Z := slOfEntries 1 1 (-1) 0 (by norm_num)

lemma sl_eq_of_val {γ : SL2Z} {a b c d : ℤ} {h : a * d - b * c = 1}
    (hγ : γ.1 = !![a, b; c, d]) : γ = slOfEntries a b c d h :=
  Subtype.ext hγ

lemma stab_iff (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2) (γ : SL2Z) :
    fAct f γ = f ↔
      (γ = eP ∨ γ = eN ∨
      (f.1 = f.2.2 ∧ f.2.1 = 0 ∧ (γ = eS ∨ γ = eS')) ∨
      (f.1 = f.2.1 ∧ f.2.1 = f.2.2 ∧ (γ = g1 ∨ γ = g2 ∨ γ = g3 ∨ γ = g4))) := by
  constructor
  · intro h
    have := key_fAct f hf γ (by rw [h]; exact hf)
    rcases this.2 with h1 | h1 | ⟨hAC, hB, h1 | h1⟩ | ⟨hAB, hBC, h1 | h1 | h1 | h1⟩
    · exact Or.inl (sl_eq_of_val h1)
    · exact Or.inr (Or.inl (sl_eq_of_val h1))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inl (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨hAC, hB, Or.inr (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inl (sl_eq_of_val h1)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inl (sl_eq_of_val h1))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inl (sl_eq_of_val h1)))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hAB, hBC, Or.inr (Or.inr (Or.inr (sl_eq_of_val h1)))⟩))
  · obtain ⟨A, B, C⟩ := f
    rintro (rfl | rfl | ⟨hAC, hB, rfl | rfl⟩ | ⟨hAB, hBC, rfl | rfl | rfl | rfl⟩)
    · simp [fAct, fval, eP, slOfEntries]
    · simp [fAct, fval, eN, slOfEntries]
    · simp only at hAC hB
      subst hAC hB
      simp [fAct, fval, eS, slOfEntries]
    · simp only at hAC hB
      subst hAC hB
      simp [fAct, fval, eS', slOfEntries]
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g1, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g2, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g3, slOfEntries]; ring_nf
    · simp only at hAB hBC
      subst hAB hBC
      simp [fAct, fval, g4, slOfEntries]; ring_nf

lemma nat_card_subtype_finset {α : Type*} [DecidableEq α] (S : Finset α) :
    Nat.card {x // x ∈ S} = S.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma card_six : ({eP, eN, g1, g2, g3, g4} : Finset SL2Z).card = 6 := by decide +kernel
lemma card_four : ({eP, eN, eS, eS'} : Finset SL2Z).card = 4 := by decide +kernel
lemma card_two : ({eP, eN} : Finset SL2Z).card = 2 := by decide +kernel

lemma stab_card (f : QF) (hf : IsReducedForm f.1 f.2.1 f.2.2) :
    Nat.card {γ : SL2Z // fAct f γ = f} =
      if f.1 = f.2.1 ∧ f.2.1 = f.2.2 then 6 else if f.2.1 = 0 ∧ f.1 = f.2.2 then 4 else 2 := by
  have hA := ((isReducedForm_iff _ _ _).1 hf).1
  split_ifs with h1 h2
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN, g1, g2, g3, g4} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨_, h, _⟩ | ⟨_, _, h | h | h | h⟩)
        · simp [h]
        · simp [h]
        · omega
        all_goals simp [h]
      · rintro (h | h | h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        all_goals exact Or.inr (Or.inr (Or.inr ⟨h1.1, h1.2, by simp [h]⟩))
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_six]
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN, eS, eS'} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨_, _, h | h⟩ | ⟨h3, h4, _⟩)
        · simp [h]
        · simp [h]
        · simp [h]
        · simp [h]
        · exfalso; exact h1 ⟨h3, h4⟩
      · rintro (h | h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1, by simp [h]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h2.2, h2.1, by simp [h]⟩))
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_four]
  · have : ∀ γ : SL2Z, fAct f γ = f ↔ γ ∈ ({eP, eN} : Finset SL2Z) := by
      intro γ
      rw [stab_iff f hf]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩)
        · simp [h]
        · simp [h]
        · exact absurd ⟨h4, h3⟩ h2
        · exact absurd ⟨h3, h4⟩ h1
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), nat_card_subtype_finset, card_two]

end RamanujanPetersson
