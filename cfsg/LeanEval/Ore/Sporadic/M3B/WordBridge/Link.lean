module

public import LeanEval.Ore.Sporadic.M3B.WordBridge.Main

/-!
# M-3B word bridge: the corpus words `tbW tbB1 tbB2 tbQ i` against positive native words

The native words `ntb*` use only the 29 KDense table permutations shared with the Norton monomial
table (they generate `M24`), so `kd_run` accepts them.
-/

public section

namespace CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.AxisCount CFSG.YGroups.Y443Native CFSG.Monster.Generated

set_option maxRecDepth 100000

/-- native word for `tbQ i` -/
@[expose] def nQ : Fin 12 → List Native.Gen
  | ⟨0, _⟩ => ntbQ0 | ⟨1, _⟩ => ntbQ1 | ⟨2, _⟩ => ntbQ2 | ⟨3, _⟩ => ntbQ3
  | ⟨4, _⟩ => ntbQ4 | ⟨5, _⟩ => ntbQ5 | ⟨6, _⟩ => ntbQ6 | ⟨7, _⟩ => ntbQ7
  | ⟨8, _⟩ => ntbQ8 | ⟨9, _⟩ => ntbQ9 | ⟨10, _⟩ => ntbQ10 | ⟨11, _⟩ => ntbQ11

theorem pairs_gw : ∀ p ∈ eqs, gw p.1 = gw p.2 := agreeAll_sound bridge_agree

theorem gw_tbW : gw tbW = gw ntbW := pairs_gw (tbW, ntbW) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbB1 : gw tbB1 = gw ntbB1 := pairs_gw (tbB1, ntbB1) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbB2 : gw tbB2 = gw ntbB2 := pairs_gw (tbB2, ntbB2) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ0 : gw (tbQ 0) = gw ntbQ0 := pairs_gw (tbQ 0, ntbQ0) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ1 : gw (tbQ 1) = gw ntbQ1 := pairs_gw (tbQ 1, ntbQ1) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ2 : gw (tbQ 2) = gw ntbQ2 := pairs_gw (tbQ 2, ntbQ2) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ3 : gw (tbQ 3) = gw ntbQ3 := pairs_gw (tbQ 3, ntbQ3) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ4 : gw (tbQ 4) = gw ntbQ4 := pairs_gw (tbQ 4, ntbQ4) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ5 : gw (tbQ 5) = gw ntbQ5 := pairs_gw (tbQ 5, ntbQ5) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ6 : gw (tbQ 6) = gw ntbQ6 := pairs_gw (tbQ 6, ntbQ6) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ7 : gw (tbQ 7) = gw ntbQ7 := pairs_gw (tbQ 7, ntbQ7) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ8 : gw (tbQ 8) = gw ntbQ8 := pairs_gw (tbQ 8, ntbQ8) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ9 : gw (tbQ 9) = gw ntbQ9 := pairs_gw (tbQ 9, ntbQ9) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ10 : gw (tbQ 10) = gw ntbQ10 := pairs_gw (tbQ 10, ntbQ10) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
theorem gw_tbQ11 : gw (tbQ 11) = gw ntbQ11 := pairs_gw (tbQ 11, ntbQ11) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])

theorem gw_tbQ (i : Fin 12) : gw (tbQ i) = gw (nQ i) := by
  fin_cases i
  · exact gw_tbQ0
  · exact gw_tbQ1
  · exact gw_tbQ2
  · exact gw_tbQ3
  · exact gw_tbQ4
  · exact gw_tbQ5
  · exact gw_tbQ6
  · exact gw_tbQ7
  · exact gw_tbQ8
  · exact gw_tbQ9
  · exact gw_tbQ10
  · exact gw_tbQ11

theorem gw_tbB1_inv : gw ntbB1i = (gw tbB1)⁻¹ := by
  have h : gw (tbB1 ++ ntbB1i) = gw ([] : List Native.Gen) := pairs_gw (tbB1 ++ ntbB1i, []) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
  rw [gw_append] at h
  have h1 : gw ([] : List Native.Gen) = 1 := by
    apply Subtype.ext; simp [wordLin_nil]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_left h

theorem gw_tbB2_inv : gw ntbB2i = (gw tbB2)⁻¹ := by
  have h : gw (tbB2 ++ ntbB2i) = gw ([] : List Native.Gen) := pairs_gw (tbB2 ++ ntbB2i, []) (by unfold eqs; simp only [List.mem_cons, true_or, or_true, List.not_mem_nil, or_false])
  rw [gw_append] at h
  have h1 : gw ([] : List Native.Gen) = 1 := by
    apply Subtype.ext; simp [wordLin_nil]
  rw [h1] at h
  exact eq_inv_of_mul_eq_one_left h

theorem wordLin_tbW : wordLin tbW = wordLin ntbW := by
  simpa using congrArg Subtype.val gw_tbW
theorem wordLin_tbB1 : wordLin tbB1 = wordLin ntbB1 := by
  simpa using congrArg Subtype.val gw_tbB1
theorem wordLin_tbB2 : wordLin tbB2 = wordLin ntbB2 := by
  simpa using congrArg Subtype.val gw_tbB2
theorem wordLin_tbQ (i : Fin 12) : wordLin (tbQ i) = wordLin (nQ i) := by
  simpa using congrArg Subtype.val (gw_tbQ i)

end CFSG.Applications.LeanEval.Ore.Sporadic.M3B.WordBridge
