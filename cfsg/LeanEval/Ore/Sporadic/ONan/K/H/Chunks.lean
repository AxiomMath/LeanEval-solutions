module

public import LeanEval.Ore.Sporadic.ONan.K.H.Data

/-!
# O'Nan, class certificate of `L3(7):2`: chunked `labInvOK`
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

variable (D : CertData)

/-- `labInvOK` for the rows `lo ≤ p < lo + len` -/
@[expose] def CertData.labInvR (lo len : ℕ) : Bool :=
  (List.range len).all fun k => (List.range D.n).all fun q =>
    D.lab (D.E.dg D.CA (lo + k)) (D.E.dg D.CA q) == D.lab (lo + k) q &&
    D.lab (D.E.dg D.CB (lo + k)) (D.E.dg D.CB q) == D.lab (lo + k) q

theorem labInvOK_of_chunks (S c : ℕ) (hS : 0 < S) (hn : D.n ≤ S * c)
    (h : ∀ j < c, D.labInvR (S * j) S = true) : D.labInvOK = true := by
  unfold CertData.labInvOK
  rw [List.all_eq_true]
  intro p hp
  rw [List.mem_range] at hp
  have hj : p / S < c := by
    rw [Nat.div_lt_iff_lt_mul hS]; nlinarith
  have := (List.all_eq_true.1 (h (p / S) hj)) (p % S) (List.mem_range.2 (Nat.mod_lt _ hS))
  have e : S * (p / S) + p % S = p := Nat.div_add_mod p S
  rw [e] at this
  exact this

end CFSG.LeanEval.Ore.CertKitFast
