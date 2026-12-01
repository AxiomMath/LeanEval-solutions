module

public import LeanEval.Ore.Sporadic.B3B.NineSyl3Lemmas
public import LeanEval.Ore.Sporadic.B3B.NineA9

/-!
# 9-layer: order-9 elements of `S` — definitions
-/

public section

namespace CFSG.LeanEval.Ore.B3B

@[expose] def A9iW : List Nat := [3, 3, 0, 0, 1, 0, 3, 0, 0, 1, 2, 3, 0, 1, 2, 2, 1, 0, 3, 3, 3, 2, 3, 2, 2, 2, 3, 2, 3, 0, 3, 0, 3, 0, 1, 1]
@[expose] def A9iD : Dg := [[0, 0, 1, 2, 0, 0, 2, 1], [0, 0, 0, 0, 1, 1, 0, 0], [0, 0, 1, 1, 0, 0, 2, 2], [0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 1, 2, 0, 0, 1, 2], [1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 1, 1], [2, 1, 0, 0, 0, 0, 0, 0]]
theorem A9iD_eval : evalW idD A9iW = A9iD := by decide +kernel
@[expose] def A9i : S := wordS A9iW
theorem A9i_rep : RepS A9iD A9i := by rw [← A9iD_eval]; exact RepS_word _

theorem A9i_eq : A9i = A9⁻¹ := by
  have h : mulD A9D (packRows A9iD) = idD := by decide +kernel
  have h1 := RepS_mul A9_rep A9i_rep
  rw [h] at h1
  have : A9 * A9i = 1 := RepS_unique h1 RepS_one
  exact (inv_eq_of_mul_eq_one_right this).symm

@[expose] def A9eD (e : Nat) : Dg := if e = 0 then A9D else A9iD
@[expose] def A9eS (e : Nat) : S := if e = 0 then A9 else A9⁻¹

theorem A9e_rep (e : Nat) : RepS (A9eD e) (A9eS e) := by
  unfold A9eD A9eS
  split_ifs
  · exact A9_rep
  · rw [← A9i_eq]; exact A9i_rep

/-- one entry of the order-9 check: `p ^ 9 = 1`, and if `p ^ 3 ≠ 1` a conjugator to `A9^±` -/
@[expose] def p9Ok (tbl : List (Nat × Nat × List Nat)) (X : Dg) : Bool :=
  (cubeD (cubeD X) == idD) &&
  (cubeD X == idD ||
    (match tbl.find? (fun e => e.1 == enc3 X) with
     | some (_, i, w) => decide (i < 2) &&
         (mulD (evalW idD w) (packRows X) == mulD (A9eD i) (packRows (evalW idD w)))
     | none => false))

theorem p9Ok_sound {tbl : List (Nat × Nat × List Nat)} {X : Dg} {p : S} (hX : RepS X p)
    (h : p9Ok tbl X = true) :
    p ^ 9 = 1 ∧ (p ^ 3 ≠ 1 → ∃ (i : Nat) (w : List Nat), i < 2 ∧ wordS w * p = A9eS i * wordS w) := by
  unfold p9Ok at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨h9, h3⟩ := h
  have hc := RepS_cube hX
  have hcc := RepS_cube hc
  refine ⟨?_, fun hp3 => ?_⟩
  · have : p * p * p * (p * p * p) * (p * p * p) = 1 := RepS_unique (h9 ▸ hcc) RepS_one
    calc p ^ 9 = p * p * p * (p * p * p) * (p * p * p) := by simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := this
  · rcases h3 with h3 | h3
    · exfalso; apply hp3
      have : p * p * p = 1 := RepS_unique (h3 ▸ hc) RepS_one
      calc p ^ 3 = p * p * p := by simp only [pow_succ, pow_zero, one_mul]
        _ = 1 := this
    · cases hf : tbl.find? (fun e => e.1 == enc3 X) with
      | none => simp [hf] at h3
      | some e =>
        obtain ⟨c, i, w⟩ := e
        simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
        obtain ⟨hi, he⟩ := h3
        refine ⟨i, w, hi, ?_⟩
        have r1 := RepS_mul (RepS_word w) hX
        have r2 := RepS_mul (A9e_rep i) (RepS_word w)
        rw [he] at r1
        exact RepS_unique r1 r2

end CFSG.LeanEval.Ore.B3B
