module

public import LeanEval.FiveTransitive.AltCase
public import CFSG.Permutation.FiveTransitive
public import LeanEval.FiveTransitive.LieCase
public import LeanEval.FiveTransitive.SporadicCase

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

theorem alt_le_of_index_two {X : Type} [Fintype X] [DecidableEq X]
    (hX : 5 ≤ Fintype.card X) (Q : Subgroup (Perm X)) (h : Q.index = 2) :
    alternatingGroup X ≤ Q := by
  haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Q.Normal := Subgroup.normal_of_index_eq_two h
  haveI : IsSimpleGroup (alternatingGroup X) := alternatingGroup.isSimpleGroup (by rwa [Nat.card_eq_fintype_card])
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Q.subgroupOf (alternatingGroup X)) with hb | ht
  · exfalso
    have h1 : (Q.subgroupOf (alternatingGroup X)).index = Q.relIndex (alternatingGroup X) := rfl
    have h2 := Subgroup.relIndex_dvd_index_of_normal (H := Q) (K := alternatingGroup X)
    rw [h, ← h1, hb, Subgroup.index_bot] at h2
    have h3 := Nat.le_of_dvd two_pos h2
    have h4 := alternatingGroup.index_eq_two (α := X)
    have h5 := (alternatingGroup X).card_mul_index
    rw [h4, Nat.card_perm] at h5
    simp only [Nat.card_eq_fintype_card] at h3 h5
    have h6 : Nat.factorial 5 ≤ (Fintype.card X).factorial := Nat.factorial_le hX
    have : Nat.factorial 5 = 120 := by decide
    omega
  · exact Subgroup.subgroupOf_eq_top.1 ht

theorem alt_le_of_card_half {X : Type} [Fintype X] [DecidableEq X]
    (hX : 5 ≤ Fintype.card X) (Q : Subgroup (Perm X))
    (h : Nat.card Q = (Fintype.card X).factorial / 2) : alternatingGroup X ≤ Q := by
  apply alt_le_of_index_two hX
  have h1 := Q.card_mul_index
  rw [Nat.card_perm, h, Nat.card_eq_fintype_card] at h1
  have h2 : 2 ∣ (Fintype.card X).factorial := Nat.dvd_factorial two_pos (by omega)
  obtain ⟨k, hk⟩ := h2
  rw [hk, Nat.mul_div_cancel_left _ two_pos] at h1
  have : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact absurd hk (by simpa using (Nat.factorial_pos _).ne')
    · exact h0
  nlinarith

theorem alt_le_of_card_factorial {X : Type} [Fintype X] [DecidableEq X]
    (Q : Subgroup (Perm X)) (h : Nat.card Q = (Fintype.card X).factorial) :
    alternatingGroup X ≤ Q := by
  have : Q = ⊤ := Subgroup.eq_top_of_card_eq Q (by rw [h, Nat.card_perm, Nat.card_eq_fintype_card])
  rw [this]; exact le_top

theorem large_aux (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∀ n : ℕ, ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      Fintype.card Y = n → 5 ≤ n → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Y _ _ Q hY hn h5
  by_cases hle : n ≤ 80
  · rcases CFSG.FiveTransitive.subgroup_card_classification_of_card_le_eighty n Y Q hY hn hle h5
      with h | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (alt_le_of_card_factorial Q (hY ▸ h))
    · exact Or.inl (alt_le_of_card_half (hY ▸ hn) Q (hY ▸ h))
    · exact Or.inr (Or.inl ⟨hY ▸ h1, h2⟩)
    · exact Or.inr (Or.inr ⟨hY ▸ h1, h2⟩)
  · refine Or.inl ?_
    by_contra hAlt
    have h81 : 81 ≤ Fintype.card Y := by omega
    obtain ⟨N, ⟨hN, _, _, hsimple, hnonab, hinj, h3, h4⟩, _⟩ :=
      CFSG.FiveTransitive.MinimalNormalFour.existsUnique_nonabelian_simple_four_transitive_minimal_normal
        Y Q (by omega) h5 hAlt
    have hS : SocleSetup Q N :=
      { normal := hN, card_ge := h81, five := h5, notAlt := hAlt, simple := hsimple,
        nonabelian := hnonab, conj_injective := hinj, three := h3, four := h4 }
    haveI := hsimple
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.classificationStatement_iff.1 hCFSG) N
    have ih' : ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (R : Subgroup (Perm Z)),
        5 ≤ Fintype.card Z → Fintype.card Z < Fintype.card Y → IsMultiplyPretransitive R Z 5 →
        alternatingGroup Z ≤ R ∨ (Fintype.card Z = 12 ∧ Nat.card R = 95040) ∨
          (Fintype.card Z = 24 ∧ Nat.card R = 244823040) :=
      fun Z _ _ R hZ hlt hR => ih _ (hY ▸ hlt) Z R rfl hZ hR
    cases i with
    | cyclic p hp =>
      exact hnonab ⟨⟨fun a b => e.injective (by simp [mul_comm])⟩⟩
    | alternating m hm => exact hS.not_alternating m hm e
    | lie d => exact hS.not_lie hCFSG ih' d e
    | sporadic s => exact hS.not_sporadic hCFSG ih' s e

/-- **Node LD.** A 5-transitive group of degree `≥ 81` contains the alternating group. -/
theorem alternatingGroup_le_of_large (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X] (P : Subgroup (Perm X))
    (hn : 81 ≤ Fintype.card X) (h5 : IsMultiplyPretransitive P X 5) :
    alternatingGroup X ≤ P := by
  by_contra hAlt
  rcases large_aux hCFSG _ X P rfl (by omega) h5 with h | ⟨h, _⟩ | ⟨h, _⟩
  · exact hAlt h
  · omega
  · omega

end CFSG.Applications.LeanEval.FiveTransitive
