module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.CoverC4
public import LeanEval.Ore.Lie.ExcResidue.MatCover.PackP
public import LeanEval.Ore.Lie.ExcResidue.MatCover.NrowsP2

/-!
# The checked table over `GF4`, packed products

Same certificate as `Table4`, but all products are computed by `pmulP` on bitmask pairs; the
witness also carries `N` as packed rows, checked once against `NstdL4`.
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

structure WitP where
  /-- Unused (kept for format stability); `N` is computed as `NrowsP L`. -/
  Np : List (ℕ × ℕ)
  Lp : List (ℕ × ℕ)
  Up : List (ℕ × ℕ)
  Y : List (ℕ × ℕ)
  Lq : List (ℕ × ℕ)
  Uq : List (ℕ × ℕ)

/-- The props certified by a successful check (`S` given as packed rows). -/
@[expose] def WitOKP (n : ℕ) (S : List (ℕ × ℕ)) (L : List ℕ) (w : WitP) : Prop :=
  pmulP n (NrowsP L) (pmulP n w.Lq w.Uq) =
      pmulP n (pmulP n w.Lp w.Up) (pmulP n (pmulP n S w.Y) S) ∧
  pmulP n w.Lq w.Uq = pmulP n (pmulP n w.Lp w.Up) w.Y ∧
  LowU (bitMatP n w.Lp) ∧ UpD (bitMatP n w.Up) ∧ LowU (bitMatP n w.Lq) ∧ UpD (bitMatP n w.Uq)

instance (n : ℕ) (S : List (ℕ × ℕ)) (L : List ℕ) (w : WitP) : Decidable (WitOKP n S L w) := by
  unfold WitOKP; infer_instance

@[expose] def chkP (n : ℕ) (S : List (ℕ × ℕ)) (L : List ℕ) (w : WitP) : Bool :=
  decide (WitOKP n S L w)

@[expose] def chunkOKP (n : ℕ) (S : List (ℕ × ℕ)) (W : List (List ℕ × WitP)) : Bool :=
  W.all fun e => chkP n S e.1 e.2

lemma chunkOKP_sound {n : ℕ} {S : List (ℕ × ℕ)} {W : List (List ℕ × WitP)}
    (h : chunkOKP n S W = true) {L : List ℕ} {w : WitP} (hm : (L, w) ∈ W) : WitOKP n S L w := by
  have := List.all_eq_true.mp h _ hm
  simpa [chkP] using this

lemma witM_of_witOKP {n : ℕ} {S : List (ℕ × ℕ)} {L : List ℕ} {w : WitP}
    (hsum : ∑ j : Fin L.length, wt4 (L.get j) = n)
    (h : WitOKP n S L w) : WitM (bitMatP n S) (NstdL4 L n) := by
  obtain ⟨h1, h2, hLp, hUp, hLq, hUq⟩ := h
  have e1 := congrArg (bitMatP n) h1
  have e2 := congrArg (bitMatP n) h2
  simp only [bitMatP_pmulP] at e1 e2
  rw [bitMatP_NrowsP L n hsum] at e1
  exact ⟨bitMatP n w.Lp * bitMatP n w.Up, bitMatP n w.Lq * bitMatP n w.Uq, bitMatP n w.Y,
    det_LU hLp hUp, det_LU hLq hUq, e1, e2⟩

end CFSG.LeanEval.Ore.ExcResidue
