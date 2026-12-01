module

public import Mathlib.Data.List.Basic

public section

namespace CFSG.LeanEval.Ore.Sporadic

@[expose] def parAux : List ℕ → ℕ → Bool
  | [], _ => true
  | q :: t, k => (k == 0 || decide (q < k)) && parAux t (k + 1)

theorem parAux_spec : ∀ (l : List ℕ) (k0 : ℕ), parAux l k0 = true →
    ∀ i < l.length, 0 < k0 + i → l.getD i 0 < k0 + i
  | [], _, _, i, hi, _ => by simp at hi
  | q :: t, k0, h, i, hi, hpos => by
    simp only [parAux, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, Nat.add_zero]
      simp only [Nat.add_zero] at hpos
      rcases h.1 with h0 | h0
      · omega
      · exact h0
    | succ i =>
      have := parAux_spec t (k0 + 1) h.2 i (by simpa using hi) (by omega)
      simp only [List.getD_cons_succ]
      omega

theorem labAll_spec (lab : List ℕ) (h : lab.all (fun x => decide (x < 4)) = true) :
    ∀ k < lab.length, lab.getD k 0 < 4 := by
  intro k hk
  rw [List.all_eq_true] at h
  have := h lab[k] (List.getElem_mem hk)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this

end CFSG.LeanEval.Ore.Sporadic
