module

public import LeanEval.Ore.Sporadic.ONan.K.Dat

/-!
# O'Nan, class certificate of `L3(7):2`: chunked versions of the point checks
-/

public section

namespace CFSG.LeanEval.Ore.ONK

/-- the `actOK` test on the points `lo ≤ i < lo + len` -/
@[expose] noncomputable def Pre.actR (P : Pre) (w : List ℕ) (T lo len : ℕ) : Bool :=
  (List.range len).all fun k =>
    decide (lv (wap w (P.xs (lo + k))) = lv (P.xs (rd 13 T (lo + k))))

theorem actOK_of_chunks (P : Pre) (w : List ℕ) (T S c : ℕ) (hS : 0 < S) (hn : P.n ≤ S * c)
    (h : ∀ j < c, P.actR w T (S * j) S = true) : P.actOK w T = true := by
  unfold Pre.actOK
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hj : i / S < c := by
    rw [Nat.div_lt_iff_lt_mul hS]; nlinarith
  have := (List.all_eq_true.1 (h (i / S) hj)) (i % S) (List.mem_range.2 (Nat.mod_lt _ hS))
  have e : S * (i / S) + i % S = i := Nat.div_add_mod i S
  rw [e] at this
  exact this

/-- the `tabOK` test, `ptsOK` test on a range -/
@[expose] noncomputable def Pre.ptsR (P : Pre) (lo len : ℕ) : Bool :=
  (List.range len).all fun k => decide (P.xs (lo + k) < 245520)

theorem ptsOK_of_chunks (P : Pre) (S c : ℕ) (hS : 0 < S) (hn : P.n ≤ S * c)
    (h : ∀ j < c, P.ptsR (S * j) S = true) : P.ptsOK = true := by
  unfold Pre.ptsOK
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  have hj : i / S < c := by
    rw [Nat.div_lt_iff_lt_mul hS]; nlinarith
  have := (List.all_eq_true.1 (h (i / S) hj)) (i % S) (List.mem_range.2 (Nat.mod_lt _ hS))
  have e : S * (i / S) + i % S = i := Nat.div_add_mod i S
  rw [e] at this
  exact this

end CFSG.LeanEval.Ore.ONK
