module

public import LeanEval.Ore.Sporadic.HNCls.Bridge5

/-!
# Bridge, part 6: letters of `Ej`
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix

/-- A packed word equals a given list word, from agreement at the 22 base points. -/
theorem wordPerm_eq_unpack_list (W n : ℕ) (v : List ℕ) (hv : ∀ l ∈ v, l < 4)
    (h : CFSG.Sporadic.HNSchreier.Data.baseList.all
      (fun b => evalP W n b == evalS v.reverse b) = true) : wordPerm (unpack W n) = wordPerm v := by
  refine wordPerm_eq_of_eval _ _ (unpack_lt W n) hv fun k => ?_
  have := List.all_eq_true.1 h _ (baseX_mem_baseList k)
  simp only [beq_iff_eq] at this
  rw [← evalP_eq, this, evalS_reverse]

theorem invW_lt (w : List ℕ) (hw : ∀ l ∈ w, l < 4) : ∀ l ∈ invW w, l < 4 := by
  intro l hl
  simp only [invW, List.mem_reverse, List.mem_map] at hl
  obtain ⟨m, hm, rfl⟩ := hl
  have := hw m hm
  unfold invL; split_ifs <;> omega

theorem Ej_lt (j : Fin 43) : ∀ l ∈ Ej j, l < 4 := by
  intro l hl
  unfold Ej at hl
  simp only [List.mem_append, List.mem_flatMap] at hl
  rcases hl with (h | ⟨z, -, h⟩) | h
  · exact cL_lt l h
  · exact Wl_lt z l h
  · exact invW_lt cL cL_lt l h

end CFSG.LeanEval.Ore.HNCls
