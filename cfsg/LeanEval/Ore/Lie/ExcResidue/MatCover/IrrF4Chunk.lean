module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4

/-!
# Chunked verification of the divisor tags (degrees 7 and 8)

`tagsOK d tags` is checked in pieces: the tag list is a concatenation of chunks, and chunk `t` placed at
offset `off` is verified by `chunkOK d off t`.
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover4

/-- the chunk `t` at offset `off` of the candidate list of degree `d` is correctly tagged -/
@[expose] def chunkOK (d off : ℕ) (t : List ℕ) : Bool :=
  ((((cands d).drop off).take t.length).zip t).all tagOne

/-- all chunks, with running offset -/
@[expose] def chunksOK (d : ℕ) : ℕ → List (List ℕ) → Prop
  | _, [] => True
  | off, t :: ts => chunkOK d off t = true ∧ chunksOK d (off + t.length) ts

theorem zip_append_split {α β : Type*} (c : List α) (t r : List β) :
    c.zip (t ++ r) = (c.take t.length).zip t ++ (c.drop t.length).zip r := by
  induction t generalizing c with
  | nil => simp
  | cons x t ih =>
    cases c with
    | nil => simp
    | cons a c => simp [ih]

theorem all_flatten_of_chunksOK (d : ℕ) :
    ∀ (tss : List (List ℕ)) (off : ℕ), chunksOK d off tss →
      ((((cands d).drop off).zip tss.flatten).all tagOne) = true
  | [], off, _ => by simp
  | t :: ts, off, h => by
    obtain ⟨h1, h2⟩ := h
    have ih := all_flatten_of_chunksOK d ts (off + t.length) h2
    rw [List.flatten_cons, zip_append_split, List.all_append]
    rw [List.drop_drop] at *
    simp only [chunkOK] at h1
    simp [h1, ih]

theorem tagsOK_of_chunks (d : ℕ) (tss : List (List ℕ)) (hlen : tss.flatten.length = (cands d).length)
    (h : chunksOK d 0 tss) : tagsOK d tss.flatten = true := by
  have := all_flatten_of_chunksOK d tss 0 h
  simp only [List.drop_zero] at this
  simp [tagsOK, hlen, this]

end CFSG.LeanEval.Ore.ExcResidue.MatCover4
