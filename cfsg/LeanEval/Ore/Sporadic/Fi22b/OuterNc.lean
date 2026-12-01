module

public import LeanEval.Ore.Sporadic.Fi22b.OuterOrd

/-!
# Fi22:2: non-conjugacy of outer representatives by order and fixed-point counts
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

/-- The pairs of outer classes with equal cycle type, needing a transporter search. -/
@[expose] def excPair (a b : ℕ) : Bool :=
  (a == 1 && b == 2) || (a == 2 && b == 1) || (a == 10 && b == 13) || (a == 13 && b == 10) ||
    (a == 12 && b == 14) || (a == 14 && b == 12)

@[expose] def pairChk : Bool :=
  (List.range 53).all fun a => (List.range 53).all fun b =>
    a == b || excPair a b || xOrd.getD a 0 != xOrd.getD b 0 ||
      (List.range (xOrd.getD a 0)).any fun i => (xVec.getD a []).getD i 0 != (xVec.getD b []).getD i 0

theorem pairChk_true : pairChk = true := by decide +kernel

theorem orderOf_conj_eq {σ τ : P} (h : IsConj σ τ) : orderOf σ = orderOf τ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  have := MulEquiv.orderOf_eq (MulAut.conj c) σ
  simpa [MulAut.conj_apply] using this.symm

theorem not_isConj_xr {a b : ℕ} (ha : a < 53) (hb : b < 53) (hab : a ≠ b)
    (hexc : excPair a b = false) : ¬ IsConj (xr a) (xr b) := by
  intro h
  have hp := pairChk_true
  simp only [pairChk, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, List.any_eq_true, decide_eq_true_eq] at hp
  have h1 := hp a ha b hb
  have ho : xOrd.getD a 0 = xOrd.getD b 0 := by
    rw [← orderOf_xr ha, ← orderOf_xr hb]; exact orderOf_conj_eq h
  rcases h1 with ((h1 | h1) | h1) | h1
  · exact hab h1
  · rw [hexc] at h1; exact absurd h1 (by simp)
  · exact h1 ho
  · obtain ⟨i, hi, hne⟩ := h1
    apply hne
    rw [← card_fix_xr ha hi, ← card_fix_xr hb (ho ▸ hi)]
    exact card_fix_conj (h.pow (i + 1))

end CFSG.LeanEval.Ore.Fi22S
