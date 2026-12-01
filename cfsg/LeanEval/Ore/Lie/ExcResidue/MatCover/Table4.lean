module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.Gen4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.DetNstd4

/-!
# The checked table over `GF4`

Witness for the key list `L` (`N = NstdL4 L n`): `P = Lp * Up` and `Q = Lq * Uq` with `Lp, Lq` unit
lower triangular and `Up, Uq` upper triangular with diagonal product `1` (so `det P = det Q = 1`),
and `Y = P⁻¹ Q`, such that `Q = P * Y` and `N * Q = P * (S * Y * S^ε)`.  This gives
`N = P S P⁻¹ · Q S^ε Q⁻¹` without storing any inverse.
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

structure Wit4 where
  Lp : List Nat
  Up : List Nat
  Y : List Nat
  Lq : List Nat
  Uq : List Nat

/-- `Nstd4` of a key list. -/
@[expose] def NstdL4 (L : List ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) GF4 :=
  if h : ∑ j : Fin L.length, wt4 (L.get j) = n then Nstd4 (fun j => L.get j) n h else 0

/-- Unit lower triangular (Boolean test). -/
@[expose] def lowUB {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    (!decide ((i : ℕ) < j) || decide (M i j = 0)) && (i != j || decide (M i j = 1))

/-- Upper triangular with diagonal product `1` (Boolean test). -/
@[expose] def upDB {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Bool :=
  ((List.finRange n).all fun i => (List.finRange n).all fun j =>
    (!decide ((j : ℕ) < i) || decide (M i j = 0))) &&
  decide (∏ i, M i i = 1)

@[expose] def LowU {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Prop := lowUB M = true
@[expose] def UpD {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Prop := upDB M = true

instance {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Decidable (LowU M) := by
  unfold LowU; infer_instance

instance {n : ℕ} (M : Matrix (Fin n) (Fin n) GF4) : Decidable (UpD M) := by
  unfold UpD; infer_instance

/-- The props certified by a successful check. -/
@[expose] def WitOK4 (n : ℕ) (S : List ℕ) (L : List ℕ) (w : Wit4) : Prop :=
  NstdL4 L n * (bitMat4 n w.Lq * bitMat4 n w.Uq) =
      (bitMat4 n w.Lp * bitMat4 n w.Up) *
        (bitMat4 n S * bitMat4 n w.Y * bitMat4 n S) ∧
    bitMat4 n w.Lq * bitMat4 n w.Uq = (bitMat4 n w.Lp * bitMat4 n w.Up) * bitMat4 n w.Y ∧
    LowU (bitMat4 n w.Lp) ∧ UpD (bitMat4 n w.Up) ∧ LowU (bitMat4 n w.Lq) ∧ UpD (bitMat4 n w.Uq)

instance (n : ℕ) (S L : List ℕ) (w : Wit4) : Decidable (WitOK4 n S L w) := by
  unfold WitOK4; infer_instance

@[expose] def chkB4 (n : ℕ) (S : List ℕ) (L : List ℕ) (w : Wit4) : Bool :=
  decide (WitOK4 n S L w)

@[expose] def chunkOK4 (n : ℕ) (S : List ℕ) (W : List (List ℕ × Wit4)) : Bool :=
  W.all fun e => chkB4 n S e.1 e.2

lemma chunkOK4_sound {n : ℕ} {S : List ℕ} {W : List (List ℕ × Wit4)}
    (h : chunkOK4 n S W = true) {L : List ℕ} {w : Wit4} (hm : (L, w) ∈ W) :
    WitOK4 n S L w := by
  have := List.all_eq_true.mp h _ hm
  simpa [chkB4] using this

/-- Key coverage: the determinant-`1` key lists of the enumeration are exactly the chunk keys, in order. -/
@[expose] def coverB4 (irr : List ℕ) (n : ℕ) (ks : List (List (List ℕ))) : Bool :=
  decide (((gen4 irr n).filter fun L => decide (detKey L = 1)) = ks.flatten)

lemma coverB4_sound {irr : List ℕ} {n : ℕ} {ks : List (List (List ℕ))}
    (h : coverB4 irr n ks = true) {L : List ℕ} (hL : L ∈ gen4 irr n) (hd : detKey L = 1) :
    ∃ k ∈ ks, L ∈ k := by
  simp only [coverB4, decide_eq_true_eq] at h
  have hm : L ∈ (gen4 irr n).filter fun L => decide (detKey L = 1) :=
    List.mem_filter.mpr ⟨hL, by simpa using hd⟩
  rw [h, List.mem_flatten] at hm
  obtain ⟨k, hk, hLk⟩ := hm
  exact ⟨k, hk, hLk⟩

end CFSG.LeanEval.Ore.ExcResidue
