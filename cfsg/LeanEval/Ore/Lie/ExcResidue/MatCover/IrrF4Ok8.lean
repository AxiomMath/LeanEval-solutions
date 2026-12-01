module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Ok
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Chunk
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T7_0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T7_1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T7_2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T7_3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_0
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_1
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_2
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_3
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_5
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_6
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_7
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_8
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_9
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_10
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_11
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_12
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_13
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_14
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF48.T8_15

/-!
# Classification of monic irreducibles over `GF4` of degree `≤ 8`

Degrees 7 and 8 are verified in chunks of 4096 candidates (`IrrF48/T*.lean`, `gen/gen_irr4_chunks.py`).
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover4

@[expose] def chunks7 : List (List ℕ) := [t7_0, t7_1, t7_2, t7_3]
@[expose] def chunks8 : List (List ℕ) := [t8_0, t8_1, t8_2, t8_3, t8_4, t8_5, t8_6, t8_7, t8_8, t8_9, t8_10, t8_11, t8_12, t8_13, t8_14, t8_15]
@[expose] def tags7 : List ℕ := chunks7.flatten
@[expose] def tags8 : List ℕ := chunks8.flatten

set_option maxRecDepth 1000000 in
theorem cands_len7 : (cands 7).length = 16384 := by decide +kernel
set_option maxRecDepth 1000000 in
theorem cands_len8 : (cands 8).length = 65536 := by decide +kernel

theorem tags7_len : tags7.length = (cands 7).length := by
  rw [cands_len7]
  simp only [tags7, chunks7, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    t7_0_len, t7_1_len, t7_2_len, t7_3_len]
theorem tags8_len : tags8.length = (cands 8).length := by
  rw [cands_len8]
  simp only [tags8, chunks8, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    t8_0_len, t8_1_len, t8_2_len, t8_3_len, t8_4_len, t8_5_len, t8_6_len, t8_7_len, t8_8_len, t8_9_len, t8_10_len, t8_11_len, t8_12_len, t8_13_len, t8_14_len, t8_15_len]

theorem chunks7_ok : chunksOK 7 0 chunks7 := by
  simp only [chunks7, chunksOK, t7_0_len, t7_1_len, t7_2_len, t7_3_len, Nat.reduceAdd, and_true]
  exact ⟨t7_0_ok, t7_1_ok, t7_2_ok, t7_3_ok⟩
theorem chunks8_ok : chunksOK 8 0 chunks8 := by
  simp only [chunks8, chunksOK, t8_0_len, t8_1_len, t8_2_len, t8_3_len, t8_4_len, t8_5_len, t8_6_len, t8_7_len, t8_8_len, t8_9_len, t8_10_len, t8_11_len, t8_12_len, t8_13_len, t8_14_len, t8_15_len, Nat.reduceAdd, and_true]
  exact ⟨t8_0_ok, t8_1_ok, t8_2_ok, t8_3_ok, t8_4_ok, t8_5_ok, t8_6_ok, t8_7_ok, t8_8_ok, t8_9_ok, t8_10_ok, t8_11_ok, t8_12_ok, t8_13_ok, t8_14_ok, t8_15_ok⟩

theorem ok7 : tagsOK 7 tags7 = true := tagsOK_of_chunks 7 chunks7 tags7_len chunks7_ok
theorem ok8 : tagsOK 8 tags8 = true := tagsOK_of_chunks 8 chunks8 tags8_len chunks8_ok

@[expose] def tagsOf8 : ℕ → List ℕ
  | 1 => tags1 | 2 => tags2 | 3 => tags3 | 4 => tags4 | 5 => tags5 | 6 => tags6
  | 7 => tags7 | 8 => tags8 | _ => []

/-- Codes `lo + 512 * hi` of the monic irreducibles of degree `1 .. 8` other than `X`. -/
@[expose] def irrBits4_8 : List ℕ :=
  ((List.range' 1 8).flatMap fun d => (irrL d (tagsOf8 d)).map fun m => m.1 + 512 * m.2).filter
    (· ≠ 2)

set_option maxRecDepth 1000000 in
theorem irrBits4_lt8 : ∀ m ∈ irrBits4_8, m < 512 * 512 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem irrBits4_ne8 : ∀ m ∈ irrBits4_8, (m % 512) ||| (m / 512) ≠ 0 := by decide +kernel

theorem irr_classify4_8 (p : GF4[X]) (hm : p.Monic) (hirr : Irreducible p) (hX : p ≠ X)
    (hd : p.natDegree ≤ 8) :
    ∃ m ∈ irrBits4_8, p = toPoly4 (m % 512) (m / 512) := by
  have hpos : 1 ≤ p.natDegree := hirr.natDegree_pos
  have key : ∀ d, 1 ≤ d → d ≤ 8 → tagsOK d (tagsOf8 d) = true := by
    intro d h1 h2
    interval_cases d
    exacts [ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8]
  obtain ⟨q, hq, hpq⟩ := irr_complete4 p.natDegree hpos _ (key _ hpos hd) p hm rfl hirr
  obtain ⟨l, h, hl, hh, hqe⟩ := mem_cands (irrL_sub hq)
  have h256 : 2 ^ p.natDegree ≤ 256 := by
    calc 2 ^ p.natDegree ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hd
      _ = 256 := by norm_num
  have hq1 : q.1 < 512 := by rw [hqe]; simp only; omega
  have hq2 : q.2 < 512 := by rw [hqe]; simp only; omega
  refine ⟨q.1 + 512 * q.2, ?_, ?_⟩
  · simp only [irrBits4_8, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range'_1]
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
