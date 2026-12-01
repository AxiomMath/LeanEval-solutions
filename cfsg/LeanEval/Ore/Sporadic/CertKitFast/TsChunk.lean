module

public import LeanEval.Ore.Sporadic.CertKitFast.SlpCons

/-!
# CertKitFast: `TsOK` and `repOK` through the cons-based program evaluation, chunked
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

namespace CertData
variable (D : CertData)

@[expose] def EallC : List (ℕ × ℕ) := slpEvalC D.E D.E0.reverse D.E0.length D.prog

@[expose] def nodeC (k : ℕ) : ℕ × ℕ := revGet D.EallC D.EallC.length k (D.E.idC, D.E.idC)

theorem Eall_rev : D.EallC.reverse = D.Eall := slpEvalC_eq D.E D.prog D.E0

theorem Eall_getD_eq (k : ℕ) : D.Eall.getD k (D.E.idC, D.E.idC) = D.nodeC k := by
  have h := revGet_reverse D.Eall k (D.E.idC, D.E.idC)
  have e : D.Eall.reverse = D.EallC := by rw [← Eall_rev, List.reverse_reverse]
  have hl : D.Eall.length = D.EallC.length := by rw [← Eall_rev, List.length_reverse]
  rw [e, hl] at h
  exact h.symm

@[expose] def repOKC (k : ℕ) : Bool :=
  let c := (D.nodeC (D.repNode.getD k 0)).1
  let X := D.nodeC (D.xNode.getD k 0)
  let Y := D.nodeC (D.yNode.getD k 0)
  (D.PWlit.getD k [] == powL D.E c D.pw (D.E.idC)) && ((D.PWlit.getD k []).getD 1 0 == c) &&
    ((List.range D.n).any fun y => D.E.dg c y != y) &&
    (c == D.E.mc (D.E.mc (D.E.mc X.1 Y.1) X.2) Y.2) && decide (D.ordL.getD k 1 ≤ D.pw) &&
    decide (2 ≤ D.pw)

theorem repOK_eq (k : ℕ) : D.repOK k = D.repOKC k := by
  unfold CertData.repOK CertData.repOKC
  simp only [Eall_getD_eq]

/-- Transversals `lo ≤ j < lo + len` of level `i` are the stated program nodes. -/
@[expose] def TsCk (i lo len : ℕ) : Bool :=
  (List.range' lo len).all fun j =>
    decide ((D.Tidx.getD i []).length ≤ j) ||
      ((D.TsLit.getD i []).getD j 0 == (D.nodeC ((D.Tidx.getD i []).getD j 0)).1)

@[expose] def TsLenOK : Bool :=
  (List.range D.m).all fun i => (D.TsLit.getD i []).length == (D.Tidx.getD i []).length

theorem TsOK_of_chunks (S : ℕ) (hS : 0 < S) (N : ℕ → ℕ) (hlen : D.TsLenOK = true)
    (hN : ∀ i < D.m, (D.Tidx.getD i []).length ≤ N i * S)
    (h : ∀ i < D.m, ∀ c < N i, D.TsCk i (c * S) S = true) : D.TsOK = true := by
  unfold CertData.TsOK CertData.TsLevel
  rw [List.all_eq_true]
  intro i hi
  have hi' := List.mem_range.1 hi
  have hl : (D.TsLit.getD i []).length = (D.Tidx.getD i []).length := by
    unfold CertData.TsLenOK at hlen
    simpa using (List.all_eq_true.1 hlen) i hi
  rw [beq_iff_eq]
  unfold CertData.TsOf
  apply List.ext_getElem
  · rw [hl, List.length_map]
  · intro j hj1 hj2
    rw [List.length_map] at hj2
    have hjN : j / S < N i := by
      rw [Nat.div_lt_iff_lt_mul hS]; exact lt_of_lt_of_le hj2 (hN i hi')
    have := List.all_eq_true.1 (h i hi' (j / S) hjN) j (by
      rw [List.mem_range'_1]
      have h2 := Nat.div_add_mod' j S
      have h3 := Nat.mod_lt j hS
      omega)
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with this | this
    · omega
    rw [List.getElem_map, Eall_getD_eq]
    have gen : ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length), l.getD j 0 = l[j] := by
      intro l j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have e1 := gen (D.TsLit.getD i []) j hj1
    have e2 := gen (D.Tidx.getD i []) j hj2
    rw [← e1, ← e2]
    exact this

end CertData

end CFSG.LeanEval.Ore.CertKitFast
