module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F2Poly
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF2Data

/-!
# Irreducible polynomials over `ZMod 2` of degree at most 8
-/

public section
noncomputable section
open Polynomial

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover

set_option maxRecDepth 100000 in
lemma irr_complete : ∀ m ∈ List.range 512, m = 0 ∨ m = 1 ∨ m = 2 ∨ m ∈ irrBits ∨
    ∃ t ∈ facts, t.1 = m ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ t.2.2 < 512 ∧ pmul t.2.1 t.2.2 = m := by
  decide +kernel

lemma toPoly_two : toPoly 2 = X := by
  ext j
  rw [coeff_toPoly, coeff_X]
  rcases j with _ | _ | j
  · simp
  · simp [show Nat.testBit 2 1 = true by decide]
  · have : (2 : ℕ).testBit (j + 2) = false := Nat.testBit_eq_false_of_lt (by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [this]

lemma not_irreducible_of_pmul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hb64 : b < 2 ^ 64) :
    ¬ Irreducible (toPoly (pmul a b)) := by
  rw [toPoly_pmul a b hb64]
  intro h
  have hd : ∀ c, 2 ≤ c → ¬ IsUnit (toPoly c) := by
    intro c hc hu
    have h1 := natDegree_toPoly (M := c) (by omega)
    have h2 : (toPoly c).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h3 : 1 ≤ c.log2 := by
      rw [Nat.le_log2 (by omega)]; simpa using hc
    omega
  rcases (h : Irreducible (toPoly a * toPoly b)).isUnit_or_isUnit rfl with h1 | h1
  · exact hd a ha h1
  · exact hd b hb h1

/-- Every irreducible polynomial over `ZMod 2` of degree `≤ 8`, other than `X`, is a listed
bit-polynomial. -/
lemma irr_classify (p : (ZMod 2)[X]) (hp : Irreducible p) (hX : p ≠ X) (hd : p.natDegree ≤ 8) :
    ∃ m ∈ irrBits, p = toPoly m := by
  obtain ⟨m, hm, rfl⟩ := exists_toPoly 9 p (by omega)
  have := irr_complete m (List.mem_range.mpr (by simpa using hm))
  rcases this with h | h | h | h | ⟨t, ht, h1, h2, h3, h5, h4⟩
  · subst h; exact absurd (by simpa [toPoly_zero] using hp) (not_irreducible_zero : ¬ Irreducible (0 : (ZMod 2)[X]))
  · subst h; exact absurd hp (by rw [toPoly_one]; exact not_irreducible_one)
  · subst h; exact absurd toPoly_two hX
  · exact ⟨m, h, rfl⟩
  · exfalso
    obtain ⟨m', a, b⟩ := t
    simp only at h1 h2 h3 h4 h5
    subst h1
    rw [← h4] at hp
    exact not_irreducible_of_pmul h2 h3 (by omega) hp

end CFSG.LeanEval.Ore.ExcResidue.MatCover
