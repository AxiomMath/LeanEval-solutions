module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen

/-!
# The checked table: witnesses attached to the sorted key lists
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Witness: row bitmasks of `P, P⁻¹, Q, Q⁻¹` and the sign of the exponent. -/
structure Wit where
  P : List Nat
  Pi : List Nat
  Q : List Nat
  Qi : List Nat
  pos : Bool

/-- `Nstd` of a key list. -/
@[expose] def NstdL (L : List ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  if h : ∑ j : Fin L.length, wt (L.get j) = n then Nstd (fun j => L.get j) n h else 0

/-- The checked identity `Nstd L = P S P⁻¹ · Q S^ε Q⁻¹`. -/
@[expose] def chkB (n : ℕ) (S Si : List ℕ) (L : List ℕ) (w : Wit) : Bool :=
  decide (NstdL L n = bitMat n w.P * bitMat n S * bitMat n w.Pi *
      (bitMat n w.Q * bitMat n (if w.pos then S else Si) * bitMat n w.Qi)) &&
  decide (bitMat n w.P * bitMat n w.Pi = 1) && decide (bitMat n w.Pi * bitMat n w.P = 1) &&
  decide (bitMat n w.Q * bitMat n w.Qi = 1) && decide (bitMat n w.Qi * bitMat n w.Q = 1)

/-- Every entry of a chunk of the witness table checks. -/
@[expose] def chunkOK (n : ℕ) (S Si : List ℕ) (W : List (List ℕ × Wit)) : Bool :=
  W.all fun e => chkB n S Si e.1 e.2

/-- The props certified by a successful `chkB`. -/
@[expose] def WitOK (n : ℕ) (S Si : List ℕ) (L : List ℕ) (w : Wit) : Prop :=
  NstdL L n = bitMat n w.P * bitMat n S * bitMat n w.Pi *
        (bitMat n w.Q * bitMat n (if w.pos then S else Si) * bitMat n w.Qi) ∧
      bitMat n w.P * bitMat n w.Pi = 1 ∧ bitMat n w.Pi * bitMat n w.P = 1 ∧
      bitMat n w.Q * bitMat n w.Qi = 1 ∧ bitMat n w.Qi * bitMat n w.Q = 1

lemma chunkOK_sound {n : ℕ} {S Si : List ℕ} {W : List (List ℕ × Wit)}
    (h : chunkOK n S Si W = true) {L : List ℕ} {w : Wit} (hm : (L, w) ∈ W) : WitOK n S Si L w := by
  have := List.all_eq_true.mp h _ hm
  simp only [chkB, Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

/-- Key coverage: every key list of the enumeration is listed in one of the chunks. -/
@[expose] def coverB (irr : List ℕ) (n : ℕ) (ks : List (List (List ℕ))) : Bool :=
  (gen irr n).all fun L => ks.any fun k => decide (L ∈ k)

lemma coverB_sound {irr : List ℕ} {n : ℕ} {ks : List (List (List ℕ))}
    (h : coverB irr n ks = true) {L : List ℕ} (hL : L ∈ gen irr n) : ∃ k ∈ ks, L ∈ k := by
  have := List.all_eq_true.mp h L hL
  simpa using this

end CFSG.LeanEval.Ore.ExcResidue
