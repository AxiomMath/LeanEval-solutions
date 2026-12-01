module

public import LeanEval.Ore.Sporadic.M3B.Syl.WordEq
public import LeanEval.Ore.Sporadic.M3B.OrderA.UbFinal
public import LeanEval.Ore.Sporadic.M3B.FixDataA

/-!
# M-3B P16: checking `word ↦ matrix` and membership in `R = rhoH0.range`
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic Matrix

/-- word check: all letters are `< 6` and the packed value of the word is the packed `M` -/
@[expose] def chk (w : List ℕ) (M : Matrix (Fin 12) (Fin 12) (ZMod 3)) : Bool :=
  w.all (fun c => decide (c / 2 < 3)) &&
    ((pk 128 3 12 (cM 128 (1 : Matrix (Fin 12) (Fin 12) (ZMod 3))) letM0 invM0 w).1 == cM 128 M)

theorem chk_letters {w : List ℕ} {M : Matrix (Fin 12) (Fin 12) (ZMod 3)} (h : chk w M = true) :
    ∀ c ∈ w, c / 2 < 3 := by
  unfold chk at h
  rw [Bool.and_eq_true] at h
  intro c hc
  exact of_decide_eq_true (List.all_eq_true.1 h.1 c hc)

theorem chk_spec {w : List ℕ} {M : Matrix (Fin 12) (Fin 12) (ZMod 3)} (h : chk w M = true) :
    ((evalW g0 w : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) = M := by
  have hl := chk_letters h
  unfold chk at h
  rw [Bool.and_eq_true] at h
  have h4 := eq_of_beq h.2
  rw [pk_word w hl] at h4
  exact cM_inj (D := 128) (p := 3) (d := 12) (by norm_num) (by norm_num) h4

theorem g0_mem (l : ℕ) (hl : l < 3) : g0 l ∈ rhoH0.range := by
  have h := gen_mem_range
  unfold g0
  split_ifs
  · exact h _ (by simp [gen1])
  · exact h _ (by simp [gen2])
  · exact h _ (by simp [gen3])

theorem chk_mem {w : List ℕ} {M : Matrix (Fin 12) (Fin 12) (ZMod 3)} (h : chk w M = true) :
    evalW g0 w ∈ rhoH0.range :=
  evalW_mem g0 3 _ (fun l hl => g0_mem l hl) w (chk_letters h)

end CFSG.LeanEval.Ore.M3B

end
