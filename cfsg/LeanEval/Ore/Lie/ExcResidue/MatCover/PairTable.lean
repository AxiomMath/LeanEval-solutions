module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.PairCover

/-!
# Checked table for the pair cover (rows as base-4 numerals)
-/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue.MatCover4

namespace CFSG.LeanEval.Ore.ExcResidue

/-- Entry in row form: source and partner on both factors, and centralizing elements of the
`GL₂` part with determinant `ω` and `ω²` (with inverses). -/
structure PEntryR where
  S3 : List ℕ
  T3 : List ℕ
  S2 : List ℕ
  T2 : List ℕ
  cW : List ℕ
  cWi : List ℕ
  cV : List ℕ
  cVi : List ℕ

instance : Inhabited PEntryR := ⟨⟨[], [], [], [], [], [], [], []⟩⟩

@[expose] def PEntryR.toE (e : PEntryR) : PEntry :=
  ⟨bitMat4 3 e.S3, bitMat4 3 e.T3, bitMat4 2 e.S2, bitMat4 2 e.T2⟩

/-- Entry well-formedness: the centralizing elements. -/
@[expose] def PEntryR.OK (e : PEntryR) : Prop :=
  bitMat4 2 e.cW * bitMat4 2 e.cWi = 1 ∧ bitMat4 2 e.cWi * bitMat4 2 e.cW = 1 ∧
  bitMat4 2 e.cW * bitMat4 2 e.S2 = bitMat4 2 e.S2 * bitMat4 2 e.cW ∧
  bitMat4 2 e.cW * bitMat4 2 e.T2 = bitMat4 2 e.T2 * bitMat4 2 e.cW ∧
  (bitMat4 2 e.cW).det = GF4.w ∧
  bitMat4 2 e.cV * bitMat4 2 e.cVi = 1 ∧ bitMat4 2 e.cVi * bitMat4 2 e.cV = 1 ∧
  bitMat4 2 e.cV * bitMat4 2 e.S2 = bitMat4 2 e.S2 * bitMat4 2 e.cV ∧
  bitMat4 2 e.cV * bitMat4 2 e.T2 = bitMat4 2 e.T2 * bitMat4 2 e.cV ∧
  (bitMat4 2 e.cV).det = GF4.v

instance (e : PEntryR) : Decidable e.OK := by unfold PEntryR.OK; infer_instance

lemma PEntryR.centOK {e : PEntryR} (h : e.OK) : CentOK e.toE := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  intro d hd
  cases d with
  | z => exact absurd rfl hd
  | o => exact ⟨1, 1, by simp, by simp, by simp, by simp, by simp⟩
  | w => exact ⟨_, _, h1, h2, h3, h4, h5⟩
  | v => exact ⟨_, _, h6, h7, h8, h9, h10⟩

/-- Witness for a class (pair of key lists): entry index and conjugators. -/
structure PWitR where
  ei : ℕ
  P3 : List ℕ
  Pi3 : List ℕ
  Q3 : List ℕ
  Qi3 : List ℕ
  P2 : List ℕ
  Pi2 : List ℕ
  Q2 : List ℕ
  Qi2 : List ℕ

@[expose] def PWitR.OK (ents : List PEntryR) (L3 L2 : List ℕ) (w : PWitR) : Prop :=
  bitMat4 3 w.P3 * bitMat4 3 w.Pi3 = 1 ∧ bitMat4 3 w.Q3 * bitMat4 3 w.Qi3 = 1 ∧
  NstdL4 L3 3 = bitMat4 3 w.P3 * bitMat4 3 (ents.getD w.ei default).S3 * bitMat4 3 w.Pi3 *
    (bitMat4 3 w.Q3 * bitMat4 3 (ents.getD w.ei default).T3 * bitMat4 3 w.Qi3) ∧
  bitMat4 2 w.P2 * bitMat4 2 w.Pi2 = 1 ∧ bitMat4 2 w.Q2 * bitMat4 2 w.Qi2 = 1 ∧
  NstdL4 L2 2 = bitMat4 2 w.P2 * bitMat4 2 (ents.getD w.ei default).S2 * bitMat4 2 w.Pi2 *
    (bitMat4 2 w.Q2 * bitMat4 2 (ents.getD w.ei default).T2 * bitMat4 2 w.Qi2) ∧
  (bitMat4 3 w.P3).det = (bitMat4 2 w.P2).det ∧ (bitMat4 3 w.Q3).det = (bitMat4 2 w.Q2).det

instance (ents : List PEntryR) (L3 L2 : List ℕ) (w : PWitR) : Decidable (PWitR.OK ents L3 L2 w) := by
  unfold PWitR.OK; infer_instance

lemma PWitR.pwit {ents : List PEntryR} {L3 L2 : List ℕ} {w : PWitR} (h : PWitR.OK ents L3 L2 w)
    (hi : w.ei < ents.length) : PWit (ents[w.ei]'hi).toE (NstdL4 L3 3) (NstdL4 L2 2) := by
  have hg : ents.getD w.ei default = ents[w.ei] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [hg] at h3 h6
  exact ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The pair table: for every pair of key lists with equal determinant, a witness, in order. -/
@[expose] def coverPair (irr3 irr2 : List ℕ) (ents : List PEntryR)
    (W : List ((List ℕ × List ℕ) × PWitR)) : Bool :=
  decide ((((gen4 irr3 3).flatMap fun L3 => (gen4 irr2 2).filterMap fun L2 =>
      if detKey L3 = detKey L2 ∧ detKey L3 ≠ 0 then some (L3, L2) else none) = W.map Prod.fst))
  && W.all (fun e => decide (PWitR.OK ents e.1.1 e.1.2 e.2 ∧ e.2.ei < ents.length))
  && ents.all (fun e => decide e.OK)

theorem pair_sound {ents : List PEntryR} {W : List ((List ℕ × List ℕ) × PWitR)}
    (h : coverPair irrBits4 irrBits4 ents W = true) :
    (∀ e ∈ ents.map PEntryR.toE, CentOK e) ∧
    ∀ L3 ∈ gen4 irrBits4 3, ∀ L2 ∈ gen4 irrBits4 2, detKey L3 = detKey L2 → detKey L3 ≠ 0 →
      ∃ e ∈ ents.map PEntryR.toE, PWit e (NstdL4 L3 3) (NstdL4 L2 2) := by
  simp only [coverPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hkeys, hW⟩, hents⟩ := h
  refine ⟨fun e he => ?_, fun L3 hL3 L2 hL2 hd hd0 => ?_⟩
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact PEntryR.centOK (by simpa using hents e' he')
  · have hmem : (L3, L2) ∈ (gen4 irrBits4 3).flatMap fun L3 => (gen4 irrBits4 2).filterMap fun L2 =>
        if detKey L3 = detKey L2 ∧ detKey L3 ≠ 0 then some (L3, L2) else none := by
      simp only [List.mem_flatMap, List.mem_filterMap]
      exact ⟨L3, hL3, L2, hL2, by rw [if_pos ⟨hd, hd0⟩]⟩
    rw [hkeys] at hmem
    obtain ⟨⟨k, w⟩, hkw, hk⟩ := List.mem_map.mp hmem
    simp only at hk
    subst hk
    have hok := hW _ hkw
    simp only [decide_eq_true_eq] at hok
    exact ⟨_, List.mem_map_of_mem (List.getElem_mem hok.2), PWitR.pwit hok.1 hok.2⟩

end CFSG.LeanEval.Ore.ExcResidue
