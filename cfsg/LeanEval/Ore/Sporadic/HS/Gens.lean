module

public import LeanEval.Ore.Sporadic.HS.Tab

/-! # HS: generators act as the stated point permutations

Checks (`genOK`, by `decide +kernel`) that the generators `α, β` act on the 1100 points as given by the coded permutation tables and are inverted by the coded inverse tables.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native Matrix

theorem Act.inv_of {g : G0} {F I : ℕ} (hg : Act g F)
    (hI : ∀ x < 1100, ev I x < 1100 ∧ ev F (ev I x) = x) : Act g⁻¹ I := by
  intro x hx
  obtain ⟨h1, h2⟩ := hI x hx
  refine ⟨h1, ?_⟩
  obtain ⟨-, h3⟩ := hg _ h1
  rw [h2] at h3
  rw [← h3, inv_smul_smul]

@[expose] def genLoop : Bool :=
  (List.range 1100).all fun x =>
    decide (ev alphaC x < 1100) && (PTS (ev alphaC x) == vecMulN D0.d colsAL (PTS x)) &&
    decide (ev alphaiC x < 1100) && (ev alphaC (ev alphaiC x) == x) &&
    decide (ev betaC x < 1100) && (PTS (ev betaC x) == vecMulN D0.d colsBL (PTS x)) &&
    decide (ev betaiC x < 1100) && (ev betaC (ev betaiC x) == x)

@[expose] def genOK : Bool := ptsOK && genLoop

theorem genOK_true : genOK = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem ptsOK_true : ptsOK = true := by
  have := genOK_true
  simp only [genOK, Bool.and_eq_true] at this
  exact this.1

theorem genLoop_spec : ∀ x < 1100,
    ev alphaC x < 1100 ∧ PTS (ev alphaC x) = vecMulN D0.d colsAL (PTS x) ∧
    ev alphaiC x < 1100 ∧ ev alphaC (ev alphaiC x) = x ∧
    ev betaC x < 1100 ∧ PTS (ev betaC x) = vecMulN D0.d colsBL (PTS x) ∧
    ev betaiC x < 1100 ∧ ev betaC (ev betaiC x) = x := by
  have h := genOK_true
  unfold genOK genLoop at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro x hx
  have := h.2 x (List.mem_range.2 hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem colsA_eq : D0.colsA = colsAL := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem colsB_eq : D0.colsB = colsBL := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem rowsMatrix_colsA : rowsMatrix D0.d D0.colsA = (matG (a D0))ᵀ := by
  show rowsMatrix D0.d (transposeRows D0.d D0.rowsA) = _
  rw [rowsMatrix_transposeRows, rowsMatrix_rowsA, matG, a_val hB]

theorem rowsMatrix_colsB : rowsMatrix D0.d D0.colsB = (matG (b D0))ᵀ := by
  show rowsMatrix D0.d (transposeRows D0.d D0.rowsB) = _
  rw [rowsMatrix_transposeRows, rowsMatrix_rowsB, matG, b_val hB]

theorem Act_a : Act (a D0) alphaC := by
  intro x hx
  obtain ⟨h1, h2, -⟩ := genLoop_spec x hx
  refine ⟨h1, ?_⟩
  rw [PV, PV, h2, ← colsA_eq, ← toVec_vecMulN rowsMatrix_colsA]

theorem Act_b : Act (b D0) betaC := by
  intro x hx
  obtain ⟨-, -, -, -, h1, h2, -⟩ := genLoop_spec x hx
  refine ⟨h1, ?_⟩
  rw [PV, PV, h2, ← colsB_eq, ← toVec_vecMulN rowsMatrix_colsB]

theorem Act_ai : Act (a D0)⁻¹ alphaiC :=
  Act.inv_of Act_a fun x hx => by
    obtain ⟨-, -, h3, h4, -⟩ := genLoop_spec x hx
    exact ⟨h3, h4⟩

theorem Act_bi : Act (b D0)⁻¹ betaiC :=
  Act.inv_of Act_b fun x hx => by
    obtain ⟨-, -, -, -, -, -, h3, h4⟩ := genLoop_spec x hx
    exact ⟨h3, h4⟩

end CFSG.LeanEval.Ore.HS
