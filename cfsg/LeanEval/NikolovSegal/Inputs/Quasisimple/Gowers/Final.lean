module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Gowers.Main

/-!
# Gowers.Final

`gowers_trick`: in a `m`-quasirandom finite group, a product of three dense subsets covers
the group (Gowers' trick; Nikolov–Segal, Annals 2007, §2).
-/

public section

namespace NikolovSegal.KeyThm.Gowers

open Finset

universe u

theorem gowers_trick : GowersTrick.{u} := by
  intro G _ _ m hq t ht X hineq g
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  let a : ℕ → G → ℝ := fun i x =>
    if h : i < k + 2 then (if x ∈ X ⟨i, h⟩ then 1 else 0) else 0
  have ha : ∀ i x, a i x = 0 ∨ a i x = 1 := by
    intro i x
    by_cases h : i < k + 2
    · by_cases hx : x ∈ X ⟨i, h⟩ <;> simp [a, h, hx]
    · simp [a, h]
  have hsz : ∀ i : Fin (k + 2), sz a i = Nat.card (X i) := by
    intro i
    simp only [sz, a, i.2, dif_pos]
    rw [Finset.sum_boole]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hPr : Pr a (k + 1) = ∏ i : Fin (k + 2), (Nat.card (X i) : ℝ) := by
    simp only [Pr]
    rw [← Fin.prod_univ_eq_prod_range (fun i => sz a i) (k + 1 + 1)]
    exact Finset.prod_congr rfl fun i _ => hsz i
  have hP : (Fintype.card G : ℝ) ^ (k + 2) < Pr a (k + 1) * (m : ℝ) ^ k := by
    rw [hPr]
    have : ((Nat.card G ^ (k + 2) : ℕ) : ℝ) < (((∏ i, Nat.card (X i)) * m ^ (k + 2 - 2) : ℕ) : ℝ) :=
      by exact_mod_cast hineq
    simpa [Nat.card_eq_fintype_card] using this
  have hpos := hseq_pos m hq ha k hP g
  obtain ⟨x, hx, hp⟩ := exists_of_hseq_ne (k + 1) g hpos.ne'
  refine ⟨x, fun i => ?_, hp.symm⟩
  have := hx i
  simpa [a, i.2] using this

end NikolovSegal.KeyThm.Gowers
