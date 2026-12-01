module

public import LeanEval.Ore.Sporadic.B3B.Order
public import LeanEval.Ore.Sporadic.B3B.Cs5Data

/-!
# B3B model: `C_S(f) ⊆ L40` (f = gS0⁴ of order 5)

1. The pair orbit `Ω = {(c1 i, c2 i)}` of `(b1,b2) = (1,3)` is closed under the four letters (`omegaOK`), hence
   `(b1 x, b2 x) ∈ Ω` for all `x ∈ S` (`S_induction`).
2. `x ∈ C_S(f)` is determined by its two images: `x = Binv * rowsQ (b1 x) (b2 x)` (the f-images of `b1, b2` form a basis).
3. A finite check over the 34560 pairs: `Binv * rowsQ` preserving `frm` and the orbit `O1` lies in `L40`.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def fG : G8 := wordGL [0, 0, 0, 0]
@[expose] def fM : Mat8 := !![1, 0, 0, 0, 1, 0, 1, 0; 0, 1, 0, 0, 0, 1, 0, 2; 0, 1, 0, 0, 0, 1, 0, 1; 2, 0, 0, 0, 2, 0, 1, 0; 2, 0, 1, 0, 1, 0, 0, 0; 0, 2, 0, 2, 0, 1, 0, 0; 0, 2, 0, 1, 0, 1, 0, 0; 1, 0, 1, 0, 2, 0, 0, 0]

theorem fM_eq : fM = (fG : Mat8) := by decide +kernel

theorem fG_mem : fG ∈ S := wordGL_mem _

@[expose] def NN : ℕ := 34560
@[expose] def NXt (l : ℕ) : ℕ := if l = 0 then NX0 else if l = 1 then NX1 else if l = 2 then NX2 else NX3
@[expose] def lk16 (t i : ℕ) : ℕ := (t >>> (16 * i)) % 65536
@[expose] def lk13 (t i : ℕ) : ℕ := (t >>> (13 * i)) % 8192
@[expose] def c1 (i : ℕ) : ℕ := lk13 C1T i
@[expose] def c2 (i : ℕ) : ℕ := lk13 C2T i

/-- closure of the pair set under the four letters, and range checks -/
@[expose] def omegaOK : Bool :=
  (List.range NN).all (fun i => Nat.blt (c1 i) 6561 && Nat.blt (c2 i) 6561 &&
    Nat.beq (c1 0) 1 && Nat.beq (c2 0) 3 && Nat.testBit O1B (c1 i)) &&
  (List.range 4).all fun l => (List.range NN).all fun i =>
    Nat.blt (lk16 (NXt l) i) NN && Nat.beq (TLt l (c1 i)) (c1 (lk16 (NXt l) i)) &&
      Nat.beq (TLt l (c2 i)) (c2 (lk16 (NXt l) i))

theorem omega_ok : omegaOK = true := by decide +kernel

/-- the property of `x` to permute the pairs of `Ω` -/
@[expose] def QOm (x : G8) : Prop :=
  ∀ i < NN, ∃ j < NN, vecN (c1 i) ᵥ* (x : Mat8) = vecN (c1 j) ∧ vecN (c2 i) ᵥ* (x : Mat8) = vecN (c2 j)

theorem omega_facts : (∀ i < NN, c1 i < 6561 ∧ c2 i < 6561 ∧ Nat.testBit O1B (c1 i) = true) ∧
    c1 0 = 1 ∧ c2 0 = 3 ∧
    ∀ l < 4, ∀ i < NN, lk16 (NXt l) i < NN ∧ TLt l (c1 i) = c1 (lk16 (NXt l) i) ∧
      TLt l (c2 i) = c2 (lk16 (NXt l) i) := by
  have h := omega_ok
  unfold omegaOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have a1 : ∀ i < NN, Nat.blt (c1 i) 6561 = true ∧ Nat.blt (c2 i) 6561 = true ∧ Nat.beq (c1 0) 1 = true ∧
      Nat.beq (c2 0) 3 = true ∧ Nat.testBit O1B (c1 i) = true := by
    intro i hi
    have := List.all_eq_true.1 h1 i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  refine ⟨fun i hi => ?_, ?_, ?_, fun l hl i hi => ?_⟩
  · obtain ⟨b1, b2, -, -, b5⟩ := a1 i hi
    exact ⟨(Nat.blt_eq ▸ b1 : c1 i < 6561), (Nat.blt_eq ▸ b2 : c2 i < 6561), b5⟩
  · exact Nat.eq_of_beq_eq_true (a1 0 (by decide)).2.2.1
  · exact Nat.eq_of_beq_eq_true (a1 0 (by decide)).2.2.2.1
  · have := List.all_eq_true.1 (List.all_eq_true.1 h2 l (List.mem_range.2 hl) |> fun h => h) i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact ⟨this.1.1, Nat.eq_of_beq_eq_true this.1.2, Nat.eq_of_beq_eq_true this.2⟩

theorem QOm_of_S : ∀ x ∈ S, QOm x := by
  obtain ⟨hr, -, -, hl⟩ := omega_facts
  have gen : ∀ l < 4, QOm (Lg l) := by
    intro l hl' i hi
    obtain ⟨hj, e1, e2⟩ := hl l hl' i hi
    obtain ⟨hc1, hc2, -⟩ := hr i hi
    refine ⟨_, hj, ?_, ?_⟩
    · have := hTL l hl' (c1 i) hc1
      rw [e1] at this
      exact this.2.2
    · have := hTL l hl' (c2 i) hc2
      rw [e2] at this
      exact this.2.2
  refine S_induction ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi; exact ⟨i, hi, by simp, by simp⟩
  · intro x y hx hy i hi
    obtain ⟨j, hj, e1, e2⟩ := hx i hi
    obtain ⟨k, hk, f1, f2⟩ := hy j hj
    refine ⟨k, hk, ?_, ?_⟩
    · rw [Units.val_mul, ← Matrix.vecMul_vecMul, e1, f1]
    · rw [Units.val_mul, ← Matrix.vecMul_vecMul, e2, f2]
  · simpa [Lg] using gen 0 (by norm_num)
  · simpa [Lg] using gen 2 (by norm_num)
  · simpa [Lg] using gen 1 (by norm_num)
  · simpa [Lg] using gen 3 (by norm_num)

end CFSG.LeanEval.Ore.B3B.H3a
