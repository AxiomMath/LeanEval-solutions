module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F3Poly
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF3Data

/-!
# Irreducible polynomials over `ZMod 3` of degree at most 8
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue.PolyL

namespace CFSG.LeanEval.Ore.ExcResidue.F3

@[expose] def monicB (m : ℕ) : Bool := (unpack3 m).getLast? == some 1

@[expose] def factorOK (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.2.1 = 0) ||
    (decide (2 ≤ (unpack3 t.2.1).length) && decide (2 ≤ (unpack3 t.2.2).length) &&
      decide (t.2.1 < 3 ^ 9) && decide (t.2.2 < 3 ^ 9) &&
      decide (lmul (unpack3 t.2.1) (unpack3 t.2.2) = unpack3 t.1))

set_option maxRecDepth 1000000 in
lemma facts_ok : facts3.all factorOK = true := by decide +kernel

set_option maxRecDepth 1000000 in
lemma facts_keys : facts3.map (·.1) = (List.range' 3 (3 ^ 9 - 3)).filter monicB := by decide +kernel

set_option maxRecDepth 1000000 in
lemma facts_irr : (facts3.filter (fun t => decide (t.2.1 = 0))).map (·.1) = 3 :: irrBits3 := by
  decide +kernel

lemma toPoly3_three : toPoly3 3 = X := by
  have : unpack3 3 = [0, 1] := by decide +kernel
  simp [toPoly3, this, toPolyL]

lemma not_unit_toPoly3 {c : ℕ} (hc0 : c ≠ 0) (hc : c < 3 ^ 9) (hlen : 2 ≤ (unpack3 c).length) :
    ¬ IsUnit (toPoly3 c) := by
  intro hu
  have h1 := natDegree_toPoly3 c hc0 (by omega)
  have h2 := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

lemma irr_classify3 (p : (ZMod 3)[X]) (hp : Irreducible p) (hm : p.Monic) (hX : p ≠ X)
    (hd : p.natDegree ≤ 8) : ∃ m ∈ irrBits3, p = toPoly3 m := by
  obtain ⟨m, hm9, rfl⟩ := exists_toPoly3 p (by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl; rw [toPoly3_zero] at hp; exact not_irreducible_zero hp
  have hlen := natDegree_toPoly3 m hm0 (by
    calc m < 3 ^ 9 := hm9
      _ ≤ 3 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hmon : monicB m = true := by
    have h1 : (toPoly3 m).leadingCoeff = 1 := hm
    unfold Polynomial.leadingCoeff at h1
    rw [hlen] at h1
    unfold toPoly3 at h1
    rw [coeff_toPolyL, List.getD_eq_getElem?_getD] at h1
    have hne : unpack3 m ≠ [] := by
      intro h
      have h0 : toPoly3 m = 0 := by unfold toPoly3; rw [h]; rfl
      rw [h0] at hp; exact not_irreducible_zero hp
    unfold monicB
    rw [List.getLast?_eq_getLast_of_ne_nil hne]
    have : (unpack3 m).length - 1 < (unpack3 m).length := by
      have := List.length_pos_of_ne_nil hne; omega
    rw [List.getElem?_eq_getElem this] at h1
    simp only [Option.getD_some] at h1
    simp [List.getLast_eq_getElem, h1]
  have hmem : m ∈ facts3.map (·.1) := by
    rw [facts_keys, List.mem_filter, List.mem_range'_1]
    refine ⟨⟨?_, by omega⟩, hmon⟩
    by_contra hlt
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl
    · have h1 : unpack3 1 = [1] := by decide +kernel
      have : toPoly3 1 = 1 := by simp [toPoly3, h1, toPolyL]
      rw [this] at hp
      exact hp.not_isUnit isUnit_one
    · have : monicB 2 = false := by decide +kernel
      rw [this] at hmon
      exact absurd hmon (by simp)
  obtain ⟨⟨m', a, b⟩, ht, hm'⟩ := List.mem_map.mp hmem
  simp only at hm'
  subst hm'
  by_cases ha : a = 0
  · have : m' ∈ (facts3.filter (fun t => decide (t.2.1 = 0))).map (·.1) :=
      List.mem_map.mpr ⟨(m', a, b), List.mem_filter.mpr ⟨ht, by simp [ha]⟩, rfl⟩
    rw [facts_irr] at this
    rcases List.mem_cons.mp this with h | h
    · subst h; exact absurd toPoly3_three hX
    · exact ⟨m', h, rfl⟩
  · exfalso
    have hok := List.all_eq_true.mp facts_ok _ ht
    simp only [factorOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    · exact ha h
    · have hprod : toPoly3 m' = toPoly3 a * toPoly3 b := by
        unfold toPoly3
        rw [← toPolyL_lmul, h5]
      have ha0 : a ≠ 0 := ha
      have hb0 : b ≠ 0 := by
        intro hb; subst hb
        simp [unpack3, unpackF_zero] at h2
      rcases hp.isUnit_or_isUnit hprod with hu | hu
      · exact not_unit_toPoly3 ha0 h3 h1 hu
      · exact not_unit_toPoly3 hb0 h4 h2 hu

lemma irrBits3_lt : ∀ m ∈ irrBits3, 0 < m ∧ m < 3 ^ 9 := by decide +kernel

end CFSG.LeanEval.Ore.ExcResidue.F3
