module

public import LeanEval.Ore.Sporadic.J4.P.P7K
import CFSG.Certificates.Kernel.Common.Harness

/-!
# J4-P, `p = 7`: the twelve commutator witnesses `[x, y] = t^a q`, `a ∈ {1, 2, 3}`,
`q ∈ {r², r, s, s r}` (kernel-checked words in the letters of `Hj`)
-/

public section

namespace CFSG.LeanEval.Ore.J4P

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT

theorem comm_of_words {xw yw gw : List Int}
    (h : Nat.beq (Wenc (xw ++ yw)) (Wenc (gw ++ yw ++ xw)) = true) :
    elt gw ∈ commutatorSet J := by
  have h1 : elt (xw ++ yw) = elt (gw ++ yw ++ xw) := word_eq_of_beq h
  rw [elt_append, elt_append, elt_append] at h1
  refine ⟨elt xw, elt yw, ?_⟩
  rw [commutatorElement_def]
  calc elt xw * elt yw * (elt xw)⁻¹ * (elt yw)⁻¹
      = (elt gw * elt yw * elt xw) * (elt xw)⁻¹ * (elt yw)⁻¹ := by rw [h1]
    _ = elt gw := by group

theorem tpow_elt (a : ℕ) : elt (List.replicate a tw).flatten = t7 ^ a := elt_replicate a tw

theorem wit_1_r2 : t7 ^ 1 * (r7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_1_r2) (yw := wy_1_r2)
    (gw := (List.replicate 1 tw).flatten ++ (rw7 ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 1 tw).flatten ++ (rw7 ++ rw7)) = t7 ^ 1 * (r7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_1_r : t7 ^ 1 * (r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_1_r) (yw := wy_1_r)
    (gw := (List.replicate 1 tw).flatten ++ (rw7)) (by quickRfl)
  have e : elt ((List.replicate 1 tw).flatten ++ (rw7)) = t7 ^ 1 * (r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_1_s : t7 ^ 1 * (s7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_1_s) (yw := wy_1_s)
    (gw := (List.replicate 1 tw).flatten ++ (sw)) (by quickRfl)
  have e : elt ((List.replicate 1 tw).flatten ++ (sw)) = t7 ^ 1 * (s7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_1_sr : t7 ^ 1 * (s7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_1_sr) (yw := wy_1_sr)
    (gw := (List.replicate 1 tw).flatten ++ (sw ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 1 tw).flatten ++ (sw ++ rw7)) = t7 ^ 1 * (s7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_2_r2 : t7 ^ 2 * (r7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_2_r2) (yw := wy_2_r2)
    (gw := (List.replicate 2 tw).flatten ++ (rw7 ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 2 tw).flatten ++ (rw7 ++ rw7)) = t7 ^ 2 * (r7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_2_r : t7 ^ 2 * (r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_2_r) (yw := wy_2_r)
    (gw := (List.replicate 2 tw).flatten ++ (rw7)) (by quickRfl)
  have e : elt ((List.replicate 2 tw).flatten ++ (rw7)) = t7 ^ 2 * (r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_2_s : t7 ^ 2 * (s7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_2_s) (yw := wy_2_s)
    (gw := (List.replicate 2 tw).flatten ++ (sw)) (by quickRfl)
  have e : elt ((List.replicate 2 tw).flatten ++ (sw)) = t7 ^ 2 * (s7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_2_sr : t7 ^ 2 * (s7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_2_sr) (yw := wy_2_sr)
    (gw := (List.replicate 2 tw).flatten ++ (sw ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 2 tw).flatten ++ (sw ++ rw7)) = t7 ^ 2 * (s7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_3_r2 : t7 ^ 3 * (r7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_3_r2) (yw := wy_3_r2)
    (gw := (List.replicate 3 tw).flatten ++ (rw7 ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 3 tw).flatten ++ (rw7 ++ rw7)) = t7 ^ 3 * (r7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_3_r : t7 ^ 3 * (r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_3_r) (yw := wy_3_r)
    (gw := (List.replicate 3 tw).flatten ++ (rw7)) (by quickRfl)
  have e : elt ((List.replicate 3 tw).flatten ++ (rw7)) = t7 ^ 3 * (r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_3_s : t7 ^ 3 * (s7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_3_s) (yw := wy_3_s)
    (gw := (List.replicate 3 tw).flatten ++ (sw)) (by quickRfl)
  have e : elt ((List.replicate 3 tw).flatten ++ (sw)) = t7 ^ 3 * (s7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

theorem wit_3_sr : t7 ^ 3 * (s7 * r7) ∈ commutatorSet J := by
  have h := comm_of_words (xw := wx_3_sr) (yw := wy_3_sr)
    (gw := (List.replicate 3 tw).flatten ++ (sw ++ rw7)) (by quickRfl)
  have e : elt ((List.replicate 3 tw).flatten ++ (sw ++ rw7)) = t7 ^ 3 * (s7 * r7) := by
    simp only [elt_append, elt_replicate, t7, r7, s7]
  rwa [e] at h

end CFSG.LeanEval.Ore.J4P
