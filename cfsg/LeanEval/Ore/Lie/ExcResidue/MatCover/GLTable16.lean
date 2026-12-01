module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC16
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF16Data

/-!
# The checked witness table for `GL₃(16)`

Witness for the key list `L` (`N = NstdL16 L 3`): `P, Q ∈ SL₃`, `Y = P⁻¹ Q`, with `Q = P * Y` and
`N * Q = P * (S * Y * S⁻¹)`.
-/

public section
noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

structure Wit16 where
  P : List Nat
  Q : List Nat
  Y : List Nat

@[expose] def detF3 (M : Matrix (Fin 3) (Fin 3) GF16) : GF16 :=
  M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0

lemma det_eq_detF3 (M : Matrix (Fin 3) (Fin 3) GF16) : M.det = detF3 M := by
  rw [Matrix.det_fin_three]
  simp only [detF3, sub_eq_add_neg, neg_gf16]

@[expose] def WitOK16 (S Si : List ℕ) (L : List ℕ) (w : Wit16) : Prop :=
  detF3 (bitMat16 3 w.P) = 1 ∧ detF3 (bitMat16 3 w.Q) = 1 ∧
  NstdL16 L 3 * bitMat16 3 w.Q = bitMat16 3 w.P * (bitMat16 3 S * bitMat16 3 w.Y * bitMat16 3 Si) ∧
  bitMat16 3 w.Q = bitMat16 3 w.P * bitMat16 3 w.Y

instance (S Si L : List ℕ) (w : Wit16) : Decidable (WitOK16 S Si L w) := by
  unfold WitOK16; infer_instance

@[expose] def chunkOK16 (S Si : List ℕ) (W : List (List ℕ × Wit16)) : Bool :=
  W.all fun e => decide (WitOK16 S Si e.1 e.2)

lemma chunkOK16_sound {S Si : List ℕ} {W : List (List ℕ × Wit16)}
    (h : chunkOK16 S Si W = true) {L : List ℕ} {w : Wit16} (hm : (L, w) ∈ W) :
    WitM16 (bitMat16 3 S) (bitMat16 3 Si) (NstdL16 L 3) := by
  have := List.all_eq_true.mp h _ hm
  simp only [decide_eq_true_eq] at this
  obtain ⟨h1, h2, h3, h4⟩ := this
  rw [← det_eq_detF3] at h1 h2
  exact ⟨_, _, _, h1, h2, h3, h4⟩

lemma chunkOK16_append {S Si : List ℕ} {W1 W2 : List (List ℕ × Wit16)}
    (h1 : chunkOK16 S Si W1 = true) (h2 : chunkOK16 S Si W2 = true) :
    chunkOK16 S Si (W1 ++ W2) = true := by
  simp only [chunkOK16, List.all_append, Bool.and_eq_true] at *
  exact ⟨h1, h2⟩

/-- Key coverage: the det-`1`, non-excluded key lists of the enumeration are exactly the keys of `W`. -/
@[expose] def coverBG16 (irr : List ℕ) (excl : List (List ℕ)) (W : List (List ℕ × Wit16)) : Bool :=
  decide (((gen16 irr 3).filter fun L => decide (detKey16 L = 1) && !decide (L ∈ excl)) =
    W.map Prod.fst)

lemma coverBG16_sound {irr : List ℕ} {excl : List (List ℕ)} {W : List (List ℕ × Wit16)}
    (h : coverBG16 irr excl W = true) {L : List ℕ} (hL : L ∈ gen16 irr 3) (hd : detKey16 L = 1) :
    L ∈ excl ∨ ∃ w, (L, w) ∈ W := by
  by_cases hs : L ∈ excl
  · exact Or.inl hs
  · right
    simp only [coverBG16, decide_eq_true_eq] at h
    have hm : L ∈ (gen16 irr 3).filter fun L => decide (detKey16 L = 1) && !decide (L ∈ excl) :=
      List.mem_filter.mpr ⟨hL, by simp [hd, hs]⟩
    rw [h] at hm
    obtain ⟨⟨L', w⟩, hm', hLL⟩ := List.mem_map.mp hm
    simp only at hLL
    subst hLL
    exact ⟨w, hm'⟩

end CFSG.LeanEval.Ore.ExcResidue
