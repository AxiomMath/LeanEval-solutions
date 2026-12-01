module

public import LeanEval.Ore.Sporadic.Fi22b.Inv.C0
public import LeanEval.Ore.Sporadic.Fi22b.Inv.C1
public import LeanEval.Ore.Sporadic.Fi22b.Inv.C2
public import LeanEval.Ore.Sporadic.Fi22b.Inv.C3
public import LeanEval.Ore.Sporadic.Fi22b.Inv.C4
public import LeanEval.Ore.Sporadic.Fi22b.Inv.C5

/-!
# Fi22:2: orders and (most) non-conjugacy of the 53 outer representatives

From the kernel-checked fixed-point counts `invChk_k` of the powers of `r_k = repXP (xW k)`:
`orderOf r_k = xOrd k`, and `r_a, r_b` are not conjugate in `Perm (Fin 3510)` unless
`(a, b)` is one of the three exceptional pairs `(1,2), (10,13), (12,14)`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

/-- The `k`-th outer representative. -/
@[expose] noncomputable def xr (k : ℕ) : P := repXP (xW.getD k [])

theorem invChk_all : ∀ k < 53, (List.range (xOrd.getD k 0)).map
    (cntAt (xW.getD k []) (xOrd.getD k 0)) = xVec.getD k [] := by
  intro k hk
  interval_cases k
  exacts [invChk_0, invChk_1, invChk_2, invChk_3, invChk_4, invChk_5, invChk_6, invChk_7,
    invChk_8, invChk_9, invChk_10, invChk_11, invChk_12, invChk_13, invChk_14, invChk_15,
    invChk_16, invChk_17, invChk_18, invChk_19, invChk_20, invChk_21, invChk_22, invChk_23,
    invChk_24, invChk_25, invChk_26, invChk_27, invChk_28, invChk_29, invChk_30, invChk_31,
    invChk_32, invChk_33, invChk_34, invChk_35, invChk_36, invChk_37, invChk_38, invChk_39,
    invChk_40, invChk_41, invChk_42, invChk_43, invChk_44, invChk_45, invChk_46, invChk_47,
    invChk_48, invChk_49, invChk_50, invChk_51, invChk_52]

theorem getD_map_range (f : ℕ → ℕ) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem card_fix_xr {k : ℕ} (hk : k < 53) {i : ℕ} (hi : i < xOrd.getD k 0) :
    Fintype.card {y : Fin 3510 // (xr k ^ (i + 1)) y = y} = (xVec.getD k []).getD i 0 := by
  have e := getD_map_range (cntAt (xW.getD k []) (xOrd.getD k 0)) hi
  rw [invChk_all k hk, cntAt_eq hi] at e
  exact e.symm

@[expose] def ordBnd : Bool := (List.range 53).all fun k => decide (0 < xOrd.getD k 0 ∧ xOrd.getD k 0 ≤ 42)

theorem ordBnd_true : ordBnd = true := by decide +kernel

theorem ord_bnd {k : ℕ} (hk : k < 53) : 0 < xOrd.getD k 0 ∧ xOrd.getD k 0 ≤ 42 := by
  have := ordBnd_true
  simp only [ordBnd, List.all_eq_true, List.mem_range, decide_eq_true_eq] at this
  exact this k hk

theorem eq_one_of_card_fix {σ : P} (h : Fintype.card {y : Fin 3510 // σ y = y} = 3510) : σ = 1 := by
  classical
  rw [Fintype.card_subtype] at h
  have h2 : (Finset.univ.filter fun y : Fin 3510 => σ y = y) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h)
  refine Equiv.ext fun y => ?_
  have := Finset.mem_filter.1 (h2 ▸ Finset.mem_univ y)
  simpa using this.2

theorem card_fix_one : Fintype.card {y : Fin 3510 // (1 : P) y = y} = 3510 := by
  simp

/-- Boolean check: `r_k^n = 1` and `r_k^(n/p) ≠ 1` for primes `p ∣ n`. -/
@[expose] def ordChk : Bool :=
  (List.range 53).all fun k =>
    (xVec.getD k []).getD (xOrd.getD k 0 - 1) 0 == 3510 &&
    (List.range 43).all fun p =>
      !decide p.Prime || !decide (p ∣ xOrd.getD k 0) ||
        ((xVec.getD k []).getD (xOrd.getD k 0 / p - 1) 0 != 3510)

theorem ordChk_true : ordChk = true := by decide +kernel

theorem orderOf_xr {k : ℕ} (hk : k < 53) : orderOf (xr k) = xOrd.getD k 0 := by
  have h := ordChk_true
  unfold ordChk at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h k hk
  have hn : 0 < xOrd.getD k 0 := (ord_bnd hk).1
  have hlt : xOrd.getD k 0 - 1 < xOrd.getD k 0 := by omega
  have hlen : ∀ i, i + 1 = xOrd.getD k 0 → i < xOrd.getD k 0 := fun i hi => by omega
  refine orderOf_eq_of_pow_and_pow_div_prime hn ?_ ?_
  · have := card_fix_xr hk hlt
    rw [Nat.sub_add_cancel hn, h1] at this
    exact eq_one_of_card_fix this
  · intro p hp hpd
    intro hone
    have hp43 : p < 43 := by
      have : p ≤ xOrd.getD k 0 := Nat.le_of_dvd hn hpd
      have h42 := (ord_bnd hk).2
      omega
    have hh := h2 p hp43
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hh
    have hpos : 0 < xOrd.getD k 0 / p := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
    have hlt2 : xOrd.getD k 0 / p - 1 < xOrd.getD k 0 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.div_lt_self hn hp.one_lt)
    have hc := card_fix_xr hk hlt2
    rw [Nat.sub_add_cancel hpos, hone] at hc
    rw [card_fix_one] at hc
    rcases hh with (hh | hh) | hh
    · exact hh hp
    · exact hh hpd
    · exact hh hc.symm

end CFSG.LeanEval.Ore.Fi22S
