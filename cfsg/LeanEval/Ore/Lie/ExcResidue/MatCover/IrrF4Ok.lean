module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4

/-!
# Classification of monic irreducibles over `GF4` of degree `≤ 6`
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover4

set_option maxRecDepth 1000000 in
theorem ok1 : tagsOK 1 tags1 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ok2 : tagsOK 2 tags2 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ok3 : tagsOK 3 tags3 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ok4 : tagsOK 4 tags4 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ok5 : tagsOK 5 tags5 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem ok6 : tagsOK 6 tags6 = true := by decide +kernel

@[expose] def tagsOf : ℕ → List ℕ
  | 1 => tags1 | 2 => tags2 | 3 => tags3 | 4 => tags4 | 5 => tags5 | 6 => tags6 | _ => []

/-- Codes `lo + 512 * hi` of the monic irreducibles of degree `1 .. 6` other than `X`. -/
@[expose] def irrBits4 : List ℕ :=
  ((List.range' 1 6).flatMap fun d => (irrL d (tagsOf d)).map fun m => m.1 + 512 * m.2).filter
    (· ≠ 2)

set_option maxRecDepth 1000000 in
theorem irrBits4_lt : ∀ m ∈ irrBits4, m < 512 * 512 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem irrBits4_ne : ∀ m ∈ irrBits4, (m % 512) ||| (m / 512) ≠ 0 := by decide +kernel

theorem toPoly4_two : toPoly4 2 0 = X := by
  ext j
  rw [coeff_toPoly4, coeff_X]
  rcases j with _ | _ | j
  · simp [cf]
  · simp [cf, show Nat.testBit 2 1 = true by decide]
  · have : (2 : ℕ).testBit (j + 2) = false := Nat.testBit_eq_false_of_lt (by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [cf, this]

theorem irr_classify4 (p : GF4[X]) (hm : p.Monic) (hirr : Irreducible p) (hX : p ≠ X)
    (hd : p.natDegree ≤ 6) :
    ∃ m ∈ irrBits4, p = toPoly4 (m % 512) (m / 512) := by
  have hpos : 1 ≤ p.natDegree := hirr.natDegree_pos
  have key : ∀ d, 1 ≤ d → d ≤ 6 → tagsOK d (tagsOf d) = true := by
    intro d h1 h2
    interval_cases d
    exacts [ok1, ok2, ok3, ok4, ok5, ok6]
  obtain ⟨q, hq, hpq⟩ := irr_complete4 p.natDegree hpos _ (key _ hpos hd) p hm rfl hirr
  obtain ⟨l, h, hl, hh, hqe⟩ := mem_cands (irrL_sub hq)
  have h128 : 2 ^ p.natDegree ≤ 64 := by
    calc 2 ^ p.natDegree ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hd
      _ = 64 := by norm_num
  have hq1 : q.1 < 512 := by rw [hqe]; simp only; omega
  have hq2 : q.2 < 512 := by rw [hqe]; simp only; omega
  refine ⟨q.1 + 512 * q.2, ?_, ?_⟩
  · simp only [irrBits4, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    refine ⟨⟨p.natDegree, ⟨hpos, by omega⟩, q, hq, rfl⟩, ?_⟩
    simp only [decide_eq_true_eq, ne_eq]
    intro h2
    apply hX
    have e1 : q.1 = 2 := by omega
    have e2 : q.2 = 0 := by omega
    rw [hpq, e1, e2, toPoly4_two]
  · rw [hpq]
    have e1 : (q.1 + 512 * q.2) % 512 = q.1 := by omega
    have e2 : (q.1 + 512 * q.2) / 512 = q.2 := by omega
    rw [e1, e2]

end CFSG.LeanEval.Ore.ExcResidue.MatCover4
