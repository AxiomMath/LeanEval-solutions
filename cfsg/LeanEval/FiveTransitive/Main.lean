module

public import LeanEval.FiveTransitive.Large
public import CFSG.Permutation.FiveTransitive

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

/-- **Node W.** The LeanEval statement, conditional on the classification. -/
theorem five_transitive_card_classification (hCFSG : TauCeti.ClassificationStatement.{0})
    (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [FaithfulSMul G X]
    (hcard : 5 ≤ Fintype.card X)
    (h5 : ∀ a b : Fin 5 → X, Function.Injective a → Function.Injective b →
      ∃ g : G, ∀ i, g • a i = b i) :
    let n := Fintype.card X
    Fintype.card G = n.factorial ∨
    (7 ≤ n ∧ Fintype.card G = n.factorial / 2) ∨
    (n = 12 ∧ Fintype.card G = 95040) ∨
    (n = 24 ∧ Fintype.card G = 244823040) := by
  classical
  intro n
  by_cases hle : n ≤ 80
  · exact CFSG.FiveTransitive.five_transitive_card_classification_of_card_le_eighty G X hcard hle h5
  · let P := (MulAction.toPermHom G X).range
    have h5P := CFSG.FiveTransitive.isMultiplyPretransitive_range_toPermHom G X 5
      (CFSG.FiveTransitive.isMultiplyPretransitive_of_explicit G X 5 h5)
    have hcardP : Nat.card P = Fintype.card G := CFSG.FiveTransitive.card_range_toPermHom G X
    have hAlt := alternatingGroup_le_of_large hCFSG P (by omega) h5P
    rcases CFSG.FiveTransitive.alt_le_perm_card_dichotomy X P (by omega) hAlt with h | h
    · exact Or.inl (by simpa only [hcardP] using h)
    · exact Or.inr (Or.inl ⟨by omega, by simpa only [hcardP] using h⟩)

end CFSG.Applications.LeanEval.FiveTransitive
