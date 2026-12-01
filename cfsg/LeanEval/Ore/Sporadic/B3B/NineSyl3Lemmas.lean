module

public import LeanEval.Ore.Sporadic.B3B.NineReps
public import LeanEval.Ore.Sporadic.B3B.NineGlue

/-!
# 9-layer: the class-representative table for elements of order 3 of the Sylow 3-subgroup
-/

public section

namespace CFSG.LeanEval.Ore.B3B

@[expose] def repsDn : Nat → Dg
  | 0 => repD0
  | 1 => repD1
  | 2 => repD2
  | _ => repD3

@[expose] def repsSn : Nat → S
  | 0 => rep0
  | 1 => rep1
  | 2 => rep2
  | _ => rep3

theorem repsn_rep (i : Nat) : RepS (repsDn i) (repsSn i) := by
  match i with
  | 0 => exact rep0_rep
  | 1 => exact rep1_rep
  | 2 => exact rep2_rep
  | n + 3 => exact rep3_rep

@[expose] def cubeD (X : Dg) : Dg := mulD (mulD X (packRows X)) (packRows X)

theorem RepS_cube {X : Dg} {p : S} (h : RepS X p) : RepS (cubeD X) (p * p * p) :=
  RepS_mul (RepS_mul h h) h

/-- one entry of the table check -/
@[expose] def p3Ok (tbl : List (Nat × Nat × List Nat)) (X : Dg) : Bool :=
  X == idD || !(cubeD X == idD) ||
    (match tbl.find? (fun e => e.1 == enc3 X) with
     | some (_, i, w) => decide (i < 4) &&
         (mulD (evalW idD w) (packRows X) == mulD (repsDn i) (packRows (evalW idD w)))
     | none => false)

theorem p3Ok_sound {tbl : List (Nat × Nat × List Nat)} {X : Dg} {p : S} (hX : RepS X p) (hp1 : p ≠ 1)
    (hp3 : p * p * p = 1) (h : p3Ok tbl X = true) :
    ∃ (i : Nat) (w : List Nat), i < 4 ∧ wordS w * p = repsSn i * wordS w := by
  unfold p3Ok at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd (RepS_unique hX (h ▸ RepS_one)) hp1
  · exfalso
    have h1 := RepS_cube hX
    rw [hp3] at h1
    have hc : cubeD X ≠ idD := by simpa using h
    exact hc (RepS_dg_unique h1 RepS_one)
  · cases hf : tbl.find? (fun e => e.1 == enc3 X) with
    | none => simp [hf] at h
    | some e =>
      obtain ⟨c, i, w⟩ := e
      simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨hi, he⟩ := h
      refine ⟨i, w, hi, ?_⟩
      have r1 := RepS_mul (RepS_word w) hX
      have r2 := RepS_mul (repsn_rep i) (RepS_word w)
      rw [he] at r1
      exact RepS_unique r1 r2

end CFSG.LeanEval.Ore.B3B
