module

public import LeanEval.Ore.Sporadic.Th3B.Class

/-!
# Th, 3B: chunked verification of the key list used by `class_upper`

`class_upper` needs `incr (cj.map (keyOf TG)) = true`.  For long conjugator lists we emit the list `KL` of
the keys, check `cj.map (keyOf TG) = KL` in chunks of `s` entries, and `incr KL` once.
-/

set_option maxRecDepth 100000

public section

namespace CFSG.LeanEval.Ore.Th3B

theorem incr_map_of_chunks {cj KL : List Nat} {f : Nat → Nat} {m s : Nat}
    (hlen : cj.length = m * s) (hKL : KL.length = m * s)
    (h : ∀ k < m, (List.range s).all
      (fun j => Nat.beq (f (cj.getD (s * k + j) 0)) (KL.getD (s * k + j) 0)) = true)
    (hinc : incr KL = true) : incr (cj.map f) = true := by
  have hs : 0 < s ∨ m * s = 0 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · right; simp [h0]
    · left; exact h0
  have heq : cj.map f = KL := by
    apply List.ext_getElem
    · simp [hlen, hKL]
    · intro i hi1 hi2
      have hi : i < m * s := by simpa [hlen] using hi1
      rcases hs with hs | hs
      · have hk : i / s < m := by
          rw [Nat.div_lt_iff_lt_mul hs]; simpa [mul_comm] using hi
        have h1 := h (i / s) hk
        rw [List.all_eq_true] at h1
        have h2 := h1 (i % s) (List.mem_range.2 (Nat.mod_lt _ hs))
        have e : s * (i / s) + i % s = i := Nat.div_add_mod i s
        rw [e] at h2
        have h3 := Nat.eq_of_beq_eq_true h2
        have hic : i < cj.length := by simpa using hi1
        rw [List.getD_eq_getElem cj 0 hic, List.getD_eq_getElem KL 0 hi2] at h3
        rw [List.getElem_map]
        exact h3
      · omega
  rw [heq]; exact hinc

end CFSG.LeanEval.Ore.Th3B
