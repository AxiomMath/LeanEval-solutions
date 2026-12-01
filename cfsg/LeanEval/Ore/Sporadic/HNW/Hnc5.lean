module

public import LeanEval.Ore.Sporadic.HN5b.OFix
public import LeanEval.Ore.Sporadic.HND.Inputs
public import LeanEval.Ore.Sporadic.HND.Comm13
public import LeanEval.Ore.Sporadic.HND.BaseOrd
public import LeanEval.Ore.Sporadic.HNW.Hnc5Fix5c

/-!
# HN: `5b`, `5c`, `5d` are pairwise separated by their fixed points on `Ω₂`

`5b` has 250 fixed lanes on `Ω₂` (`HN5b.fix_5b`), `5c` has none (same `FixKit.fixOKP` kernel
check, 1 539 000 lanes, in `HNW/Hnc5Fix5c.lean`), and neither has `5d`: its word is the square of the
`5c` word, which has order `5` (`HND.ord_base`), so `rep5c = rep5d ^ 3` fixes every point `rep5d`
fixes.  Conjugate elements have equally many fixed points, so
`hnc_5b_5c` and `hnc_5b_5d` follow.  (`5c`/`5d` themselves have the same count: `hnc_5c_5d` needs another invariant.)
-/

public section

namespace CFSG.LeanEval.Ore.HNW

open CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNCls CFSG.LeanEval.Ore.HND

@[expose] def rep5dw : List ℕ := [3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 2, 0]

theorem repW_nine' : repW ⟨9, by decide⟩ = HN5b.rep5bw := by decide +kernel
theorem repW_ten : repW ⟨10, by decide⟩ = rep5cw := by decide +kernel
theorem repW_eleven : repW ⟨11, by decide⟩ = rep5dw := by decide +kernel

theorem fix_5c : Nat.card {x : Fin 1539000 // HN5b.ev rep5cw • x = x} = 0 := by
  have := FixKit.fixOKP_sound (k := 21) (n := 1539000) (m := 4) (by norm_num) FixKit.popOK_K21
    HN5b.sigL HN5b.LL HN5b.hL fix_ok_5c
  simpa [HN5b.prod_sigL] using this

theorem coe_jEquivP_letter' (l : ℕ) :
    ((jEquivP (HN5b.letterJ l) : PH) : Equiv.Perm X) = Ore.HNFix.letter l := by
  rcases l with _ | _ | _ | _ | l
  · exact coe_jEquivP_aJ
  · simp [HN5b.letterJ, Ore.HNFix.letter, coe_jEquivP_aJ]
  · exact coe_jEquivP_bJ
  · simp [HN5b.letterJ, Ore.HNFix.letter, coe_jEquivP_bJ]
  · simp [HN5b.letterJ, Ore.HNFix.letter]

theorem wordPH_ev' (w : List ℕ) : wordPH w = jEquivP (HN5b.ev w) := by
  apply Subtype.ext
  rw [coe_wordPH]
  unfold Ore.HNFix.wordPerm HN5b.ev
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Subgroup.coe_mul]
    rw [coe_jEquivP_letter', ih]

/-- the `5d` word is the square of the `5c` word -/
theorem ev_rep5dw : HN5b.ev rep5dw = HN5b.ev rep5cw ^ 2 := by
  have h : rep5dw = rep5cw ++ rep5cw := by decide
  rw [h, pow_two]
  simp only [HN5b.ev, List.map_append, List.prod_append]

/-- the `5c` representative has order `5` (`HND.ord_base` for class `10`) -/
theorem orderOf_ev_rep5cw : orderOf (HN5b.ev rep5cw) = 5 := by
  have h := ord_base ⟨10, by decide⟩
  have hb : rwBase ⟨10, by decide⟩ = rep5cw := by decide
  have ho : ordTabC ⟨10, by decide⟩ = 5 := by decide
  rw [hb, ho, wordPH_ev'] at h
  rwa [MulEquiv.orderOf_eq] at h

/-- `rep5d` has no fixed point on `Ω₂`: a fixed point of `g ^ 2` is one of `(g ^ 2) ^ 3 = g`
when `orderOf g = 5`, and `g = rep5c` has none (`fix_5c`) -/
theorem fix_5d : Nat.card {x : Fin 1539000 // HN5b.ev rep5dw • x = x} = 0 := by
  have hE : IsEmpty {x : Fin 1539000 // HN5b.ev rep5cw • x = x} :=
    Finite.card_eq_zero_iff.1 fix_5c
  refine Finite.card_eq_zero_iff.2 ⟨fun ⟨x, hx⟩ => hE.false ⟨x, ?_⟩⟩
  rw [ev_rep5dw] at hx
  have h3 := pow_mem (MulAction.mem_stabilizer_iff.2 hx) 3
  have hg : (HN5b.ev rep5cw ^ 2) ^ 3 = HN5b.ev rep5cw := by
    rw [← pow_mul, ← pow_mod_orderOf, orderOf_ev_rep5cw]
    norm_num
  rw [hg] at h3
  exact MulAction.mem_stabilizer_iff.1 h3

theorem isConj_of_PH {u v : JH} (h : IsConj (jEquivP u) (jEquivP v)) : IsConj u v := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨d, rfl⟩ := jEquivP.surjective c
  refine isConj_iff.2 ⟨d, jEquivP.injective ?_⟩
  simpa using hc

theorem hnc_fix {w w' : List ℕ} {n n' : ℕ}
    (h : Nat.card {x : Fin 1539000 // HN5b.ev w • x = x} = n)
    (h' : Nat.card {x : Fin 1539000 // HN5b.ev w' • x = x} = n') (hne : n ≠ n') :
    ¬ IsConj (wordPH w) (wordPH w') := by
  intro hc
  rw [wordPH_ev', wordPH_ev'] at hc
  have := card_fix_eq_of_isConj (X := Fin 1539000) (isConj_of_PH hc)
  omega

theorem hnc_5b_5c' : ¬ IsConj (repP ⟨9, by norm_num⟩) (repP ⟨10, by norm_num⟩) := by
  unfold repP
  rw [repW_nine', repW_ten]
  exact hnc_fix HN5b.fix_5b fix_5c (by norm_num)

theorem hnc_5b_5d' : ¬ IsConj (repP ⟨9, by norm_num⟩) (repP ⟨11, by norm_num⟩) := by
  unfold repP
  rw [repW_nine', repW_eleven]
  exact hnc_fix HN5b.fix_5b fix_5d (by norm_num)

end CFSG.LeanEval.Ore.HNW
