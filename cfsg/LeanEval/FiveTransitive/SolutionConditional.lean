module

public import Mathlib
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.FiveTransitive.Main

public section

theorem five_transitive_card_classification (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [FaithfulSMul G X]
    (hcard : 5 ≤ Fintype.card X)
    (h5 : ∀ a b : Fin 5 → X, Function.Injective a → Function.Injective b →
      ∃ g : G, ∀ i, g • a i = b i)
    (hCFSG : TauCeti.ClassificationStatement.{0}) :
    let n := Fintype.card X
    Fintype.card G = n.factorial ∨
    (7 ≤ n ∧ Fintype.card G = n.factorial / 2) ∨
    (n = 12 ∧ Fintype.card G = 95040) ∨
    (n = 24 ∧ Fintype.card G = 244823040) := by
  exact CFSG.Applications.LeanEval.FiveTransitive.five_transitive_card_classification hCFSG
    G X hcard h5
